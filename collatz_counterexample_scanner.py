#!/usr/bin/env python3
"""Exact finite scanner for Collatz counterexamples and corridor candidates.

The scanner uses the accelerated map on odd positive integers

    T(n) = (3*n + 1) / 2^v2(3*n + 1).

For each start it performs exact integer arithmetic and returns one of three
statuses:

``reached_one``
    The orbit reached 1.  This is an exact finite verification for that start.

``nontrivial_cycle``
    An odd value other than 1 repeated.  This would be a genuine Collatz
    counterexample and the JSON report contains the complete cycle.

``unresolved``
    The configured accelerated-step limit was reached.  This is only a
    candidate for further investigation, never a proof of divergence.

The candidate diagnostics come from ``The Collatz Corridor``.  If

    K_r = sum_{j<r} v2(3*n_j+1),  S_r = K_r - r*log_2(3),

then the initial noncrossing lifetime is the largest r for which S_j < 0 for
all j <= r.  The script also records departure from the logarithmic strip

    -c*log_2(r+1)-B <= S_r <= 0,

using the paper's improved global-average threshold
``c__ = 0.05268085860797145`` by default.  The unconditional harmonic-packing
coefficient is ``a_H = 1/9``, giving the proved ceiling
``c_max = 0.9415697474968603``.  The sharper values ``237/2816`` and
``4401/54272`` are retained only as explicitly conditional diagnostics.
These quantities rank rare candidates; they do not replace the full orbit test.

Examples
--------
Check one supplied integer::

    python3 collatz_counterexample_scanner.py --number 27 --max-steps 10000

Exhaustively scan odd starts below one million with four workers::

    python3 collatz_counterexample_scanner.py \
        --start 3 --stop 1000000 --max-steps 10000 --workers 4 \
        --output output/collatz_counterexample_scan.json

Sample 10,000 odd 500-bit starts::

    python3 collatz_counterexample_scanner.py \
        --random-bits 500 --samples 10000 --max-steps 20000 \
        --output output/collatz_counterexample_500bit.json

The scan is finite.  No finite step cap can prove that an unresolved orbit
diverges; only a detected nontrivial cycle is an immediately certified
counterexample.
"""

from __future__ import annotations

import argparse
import heapq
import json
import math
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, dataclass, replace
from pathlib import Path
from typing import Iterable, Iterator, Sequence


ALPHA = math.log2(3.0)
# beta is the parity-one frequency on the critical line.
BETA = math.log(2.0, 3.0)


def binary_entropy_bits(probability: float) -> float:
    """Binary entropy in bits, with the endpoint convention H(0)=H(1)=0."""

    if probability <= 0.0 or probability >= 1.0:
        return 0.0
    return -(
        probability * math.log2(probability)
        + (1.0 - probability) * math.log2(1.0 - probability)
    )


H2_BETA = binary_entropy_bits(BETA)
C_STAR = 0.035856760034048669
C_DOUBLE_STAR = 1.0 / H2_BETA - 1.0
# The manuscript's unconditional harmonic-packing estimate uses 1/9.
# The stronger 237/2816 and 4401/54272 refinements require an additional
# compression theorem and are therefore reported as conditional only.
A_H_UNCONDITIONAL = 1.0 / 9.0
A_H_CONDITIONAL_237 = 237.0 / 2816.0
A_H_CONDITIONAL_4401 = 4401.0 / 54272.0
C_MAX_UNCONDITIONAL = 1.0 / H2_BETA - A_H_UNCONDITIONAL
C_MAX_CONDITIONAL_237 = 1.0 / H2_BETA - A_H_CONDITIONAL_237
C_MAX_CONDITIONAL_4401 = 1.0 / H2_BETA - A_H_CONDITIONAL_4401

# Backward-compatible aliases for older notebooks/tests.  They refer to the
# previously reported 237/2816 refinement, not to the unconditional theorem.
A_H = A_H_CONDITIONAL_237
C_MAX = C_MAX_CONDITIONAL_237


def valuation_two(value: int) -> int:
    """Return v_2(value) for a positive even integer."""

    return (value & -value).bit_length() - 1


def odd_part(value: int) -> int:
    """Remove all initial factors of two from a positive integer."""

    if value <= 0:
        raise ValueError("the supplied integer must be positive")
    return value >> valuation_two(value) if value % 2 == 0 else value


@dataclass(frozen=True, slots=True)
class ScanConfig:
    max_steps: int
    corridor_c: float
    corridor_B: float
    factor_length: int
    capture_word: bool = False


@dataclass(frozen=True, slots=True)
class OrbitResult:
    start: int
    status: str
    accelerated_steps: int
    total_divisions: int
    terminal_value: int
    maximum_value: int
    maximum_step: int
    first_descent_step: int | None
    first_crossing_step: int | None
    initial_noncrossing_steps: int
    corridor_exit_step: int | None
    deepest_surplus: float
    deepest_surplus_step: int
    record_minimum_count: int
    top_gap_stabilization_step: int | None
    cycle_start_step: int | None
    cycle: tuple[int, ...]
    valuations: tuple[int, ...]
    parity_factor_complexity: int | None
    parity_factor_entropy: float | None

    @property
    def is_counterexample(self) -> bool:
        return self.status == "nontrivial_cycle"

    @property
    def is_unresolved(self) -> bool:
        return self.status == "unresolved"

    def ranking_key(self) -> tuple[int, int, int, int]:
        """Order candidates by corridor lifetime, runtime, and height."""

        return (
            self.initial_noncrossing_steps,
            self.accelerated_steps,
            self.maximum_value.bit_length(),
            self.start,
        )


def parity_factor_statistics(
    valuations: Sequence[int], factor_length: int
) -> tuple[int | None, float | None]:
    """Return factor complexity and its normalized log rate.

    An accelerated valuation k corresponds to the shortcut parity block
    ``1 0^(k-1)``.  The calculation is diagnostic and is deliberately capped
    by ``factor_length``; it is not used to decide an orbit's status.
    """

    if factor_length <= 0:
        return None, None
    bit_count = sum(valuations)
    if bit_count < factor_length:
        return 0, 0.0

    parity = bytearray(bit_count)
    offset = 0
    for k in valuations:
        parity[offset] = 1
        offset += k
    factors = {
        bytes(parity[index : index + factor_length])
        for index in range(bit_count - factor_length + 1)
    }
    complexity = len(factors)
    entropy = math.log2(complexity) / factor_length if complexity else 0.0
    return complexity, entropy


def trace_odd_start(start: int, config: ScanConfig) -> OrbitResult:
    """Trace one odd start exactly through a finite accelerated horizon."""

    if start <= 0 or start % 2 == 0:
        raise ValueError("start must be a positive odd integer")

    value = start
    cumulative = 0
    power_three = 1
    maximum = start
    maximum_step = 0
    first_descent: int | None = None
    first_crossing: int | None = None
    corridor_exit: int | None = None
    deepest_surplus = 0.0
    deepest_step = 0
    record_count = 0
    top_gap_stabilization: int | None = None
    seen: dict[int, int] = {start: 0}
    orbit_values: list[int] = [start]
    valuations: list[int] = []
    capture_valuations = config.capture_word or config.factor_length > 0
    cycle_start: int | None = None
    cycle: tuple[int, ...] = ()
    status = "unresolved"

    for step in range(1, config.max_steps + 1):
        numerator = 3 * value + 1
        k = valuation_two(numerator)
        value = numerator >> k
        if capture_valuations:
            valuations.append(k)
        cumulative += k
        power_three *= 3
        orbit_values.append(value)

        if value > maximum:
            maximum = value
            maximum_step = step
        if first_descent is None and value < start:
            first_descent = step

        # This comparison is exact: 2^K_r > 3^r iff S_r > 0.
        if first_crossing is None and (1 << cumulative) > power_three:
            first_crossing = step

        # Floating point is used only to annotate the logarithmic depth.  It
        # never affects cycle detection, reachability of 1, or critical-line
        # crossing.
        surplus = cumulative - step * ALPHA
        if surplus < deepest_surplus:
            deepest_surplus = surplus
            deepest_step = step
            record_count += 1
        if (
            corridor_exit is None
            and surplus < -config.corridor_c * math.log2(step + 1) - config.corridor_B
        ):
            corridor_exit = step

        # For a realized positive start the paper's top gap is n mod 2^K.
        # It has stabilized once the growing binary modulus exceeds n.
        if top_gap_stabilization is None and cumulative >= start.bit_length():
            top_gap_stabilization = step

        if value == 1:
            status = "reached_one"
            break
        previous = seen.get(value)
        if previous is not None:
            status = "nontrivial_cycle"
            cycle_start = previous
            cycle = tuple(orbit_values[previous:-1])
            break
        seen[value] = step
    else:
        step = config.max_steps

    initial_noncrossing = (
        first_crossing - 1 if first_crossing is not None else step
    )
    complexity, factor_entropy = parity_factor_statistics(valuations, config.factor_length)
    return OrbitResult(
        start=start,
        status=status,
        accelerated_steps=step,
        total_divisions=cumulative,
        terminal_value=value,
        maximum_value=maximum,
        maximum_step=maximum_step,
        first_descent_step=first_descent,
        first_crossing_step=first_crossing,
        initial_noncrossing_steps=initial_noncrossing,
        corridor_exit_step=corridor_exit,
        deepest_surplus=deepest_surplus,
        deepest_surplus_step=deepest_step,
        record_minimum_count=record_count,
        top_gap_stabilization_step=top_gap_stabilization,
        cycle_start_step=cycle_start,
        cycle=cycle,
        valuations=tuple(valuations),
        parity_factor_complexity=complexity,
        parity_factor_entropy=factor_entropy,
    )


def _trace_job(job: tuple[int, ScanConfig]) -> OrbitResult:
    start, config = job
    return trace_odd_start(start, config)


def odd_range(first: int, stop: int) -> range:
    """Return odd starts in the inclusive interval [first, stop]."""

    first = max(1, first)
    if first % 2 == 0:
        first += 1
    return range(first, stop + 1, 2)


def random_odd_starts(bits: int, samples: int, seed: int) -> list[int]:
    if bits < 2:
        raise ValueError("random bit length must be at least two")
    generator = random.Random(seed)
    top_bit = 1 << (bits - 1)
    return [generator.getrandbits(bits) | top_bit | 1 for _ in range(samples)]


def scan_results(
    starts: Iterable[int], config: ScanConfig, workers: int, chunk_size: int
) -> Iterator[OrbitResult]:
    jobs = ((start, config) for start in starts)
    if workers == 1:
        for job in jobs:
            yield _trace_job(job)
        return
    try:
        executor = ProcessPoolExecutor(max_workers=workers)
    except (OSError, PermissionError) as error:
        # Some restricted containers disable POSIX semaphores.  Correctness
        # does not depend on multiprocessing, so fall back transparently.
        print(
            f"warning: multiprocessing unavailable ({error}); using one worker",
            file=sys.stderr,
        )
        for job in jobs:
            yield _trace_job(job)
        return
    with executor:
        yield from executor.map(_trace_job, jobs, chunksize=chunk_size)


def compact_result(result: OrbitResult, keep_word: bool) -> dict[str, object]:
    payload = asdict(result)
    payload["cycle"] = list(result.cycle)
    payload["valuations"] = list(result.valuations) if keep_word else []
    payload["candidate_attributes"] = {
        "finite_horizon_non_crossing": result.first_crossing_step is None,
        "remains_in_logarithmic_corridor": (
            result.first_crossing_step is None
            and result.corridor_exit_step is None
        ),
        "requires_longer_check": result.status == "unresolved",
        "certified_counterexample": result.is_counterexample,
    }
    return payload


def print_record(label: str, result: OrbitResult) -> None:
    crossing = (
        "none" if result.first_crossing_step is None else str(result.first_crossing_step)
    )
    print(
        f"{label}: n={result.start} status={result.status} "
        f"steps={result.accelerated_steps} noncrossing={result.initial_noncrossing_steps} "
        f"first_crossing={crossing} max_bits={result.maximum_value.bit_length()}"
    )


def run_scan(args: argparse.Namespace) -> int:
    detail_config = ScanConfig(
        max_steps=args.max_steps,
        corridor_c=args.corridor_c,
        corridor_B=args.corridor_B,
        factor_length=args.factor_length,
        capture_word=True,
    )
    # The range pass returns only scalar diagnostics.  Full valuation words and
    # factor complexity are replayed for counterexamples, unresolved starts,
    # and final record holders.  This keeps a million-start scan practical.
    scan_config = replace(detail_config, factor_length=0, capture_word=False)
    if args.number is not None:
        normalized = odd_part(args.number)
        starts = [normalized]
        mode = {
            "kind": "single_number",
            "input": args.number,
            "odd_part": normalized,
        }
        requested = 1
    elif args.random_bits is not None:
        starts: Iterable[int] = random_odd_starts(
            args.random_bits, args.samples, args.seed
        )
        mode: dict[str, object] = {
            "kind": "random",
            "bits": args.random_bits,
            "samples": args.samples,
            "seed": args.seed,
        }
        requested = args.samples
    elif args.starts_file is not None:
        raw_starts = [
            int(line.strip())
            for line in args.starts_file.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")
        ]
        if any(start <= 0 or start % 2 == 0 for start in raw_starts):
            raise ValueError("every value in --starts-file must be positive and odd")
        starts = raw_starts
        mode = {"kind": "file", "path": str(args.starts_file)}
        requested = len(raw_starts)
    else:
        starts = odd_range(args.start, args.stop)
        mode = {"kind": "exhaustive_odd_range", "start": args.start, "stop": args.stop}
        requested = len(starts)

    output = args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    candidate_jsonl = output.with_suffix(".candidates.jsonl")
    counterexamples: list[OrbitResult] = []
    unresolved: list[OrbitResult] = []
    longest_noncrossing: OrbitResult | None = None
    longest_runtime: OrbitResult | None = None
    top_heap: list[tuple[tuple[int, int, int, int], int, OrbitResult]] = []
    detailed_cache: dict[int, OrbitResult] = {}
    status_counts = {"reached_one": 0, "nontrivial_cycle": 0, "unresolved": 0}
    scanned = 0

    with candidate_jsonl.open("w", encoding="utf-8") as candidate_file:
        for result in scan_results(starts, scan_config, args.workers, args.chunk_size):
            scanned += 1
            status_counts[result.status] += 1
            if (
                longest_noncrossing is None
                or result.initial_noncrossing_steps
                > longest_noncrossing.initial_noncrossing_steps
            ):
                longest_noncrossing = result
                print_record("new noncrossing record", result)
            if (
                longest_runtime is None
                or result.accelerated_steps > longest_runtime.accelerated_steps
            ):
                longest_runtime = result

            item = (result.ranking_key(), scanned, result)
            if len(top_heap) < args.keep_top:
                heapq.heappush(top_heap, item)
            elif item[0] > top_heap[0][0]:
                heapq.heapreplace(top_heap, item)

            if result.is_counterexample:
                result = trace_odd_start(result.start, detail_config)
                detailed_cache[result.start] = result
                counterexamples.append(result)
                candidate_file.write(
                    json.dumps(compact_result(result, keep_word=True)) + "\n"
                )
                candidate_file.flush()
                print_record("COUNTEREXAMPLE", result)
                if args.stop_on_counterexample:
                    break
            elif result.is_unresolved:
                result = trace_odd_start(result.start, detail_config)
                detailed_cache[result.start] = result
                unresolved.append(result)
                candidate_file.write(
                    json.dumps(compact_result(result, keep_word=True)) + "\n"
                )

            if args.progress_every and scanned % args.progress_every == 0:
                print(
                    f"progress: {scanned}/{requested} starts; "
                    f"unresolved={len(unresolved)} cycles={len(counterexamples)}",
                    file=sys.stderr,
                )

    def detailed(result: OrbitResult | None) -> OrbitResult | None:
        if result is None:
            return None
        cached = detailed_cache.get(result.start)
        if cached is not None:
            return cached
        replayed = trace_odd_start(result.start, detail_config)
        detailed_cache[result.start] = replayed
        return replayed

    top_results = [
        detailed(item[2]) for item in sorted(top_heap, reverse=True)
    ]
    top_results = [item for item in top_results if item is not None]
    longest_noncrossing = detailed(longest_noncrossing)
    longest_runtime = detailed(longest_runtime)
    payload = {
        "schema": "collatz-counterexample-scan-v1",
        "mode": mode,
        "configuration": {
            key: value
            for key, value in asdict(detail_config).items()
            if key != "capture_word"
        },
        "corridor_theory": {
            "alpha": ALPHA,
            "beta": BETA,
            "binary_entropy_at_beta": H2_BETA,
            "legacy_c_star": C_STAR,
            "global_average_c_double_star": C_DOUBLE_STAR,
            "harmonic_packing_coefficient_a_H_unconditional": A_H_UNCONDITIONAL,
            "method_ceiling_c_max_unconditional": C_MAX_UNCONDITIONAL,
            "conditional_harmonic_packing_coefficient_237_2816": A_H_CONDITIONAL_237,
            "conditional_method_ceiling_c_max_237_2816": C_MAX_CONDITIONAL_237,
            "conditional_harmonic_packing_coefficient_4401_54272": A_H_CONDITIONAL_4401,
            "conditional_method_ceiling_c_max_4401_54272": C_MAX_CONDITIONAL_4401,
            "interpretation": (
                "c_double_star is the improved strict corridor threshold; "
                "c_max_unconditional is the proved harmonic-packing ceiling. "
                "The 237/2816 and 4401/54272 ceilings are conditional refinements. "
                "None is a proof of universal Collatz convergence."
            ),
        },
        "workers": args.workers,
        "requested_starts": requested,
        "scanned_starts": scanned,
        "status_counts": status_counts,
        "certified_counterexample_found": bool(counterexamples),
        "interpretation": {
            "reached_one": "exactly verified for that start",
            "nontrivial_cycle": "genuine finite Collatz counterexample",
            "unresolved": "finite-horizon candidate only; not proof of divergence",
        },
        "longest_noncrossing": (
            compact_result(longest_noncrossing, keep_word=True)
            if longest_noncrossing
            else None
        ),
        "longest_runtime": (
            compact_result(longest_runtime, keep_word=True) if longest_runtime else None
        ),
        "top_candidates": [compact_result(item, keep_word=True) for item in top_results],
        "counterexamples": [
            compact_result(item, keep_word=True) for item in counterexamples
        ],
        "unresolved_count": len(unresolved),
        "candidate_jsonl": str(candidate_jsonl),
    }
    output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print("\nscan summary")
    print(f"  scanned odd starts: {scanned}")
    print(f"  reached 1:          {status_counts['reached_one']}")
    print(f"  nontrivial cycles:  {status_counts['nontrivial_cycle']}")
    print(f"  unresolved:         {status_counts['unresolved']}")
    if longest_noncrossing:
        print_record("  longest initial corridor", longest_noncrossing)
    print(f"  report:             {output}")
    print(f"  candidate stream:   {candidate_jsonl}")
    if mode["kind"] == "single_number":
        original = mode["input"]
        if counterexamples:
            print(f"VERDICT for {original}: CERTIFIED COUNTEREXAMPLE (nontrivial cycle).")
        elif unresolved:
            print(
                f"VERDICT for {original}: UNKNOWN after {args.max_steps} accelerated steps; "
                "increase --max-steps."
            )
        else:
            print(f"VERDICT for {original}: NOT A COUNTEREXAMPLE; its orbit reaches 1.")
    if counterexamples:
        print("CERTIFIED COUNTEREXAMPLE FOUND")
        return 2
    if unresolved:
        print(
            "No finite counterexample was proved; unresolved starts require a larger --max-steps."
        )
        return 1
    print("No counterexample in this finite scan: every tested start reached 1.")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Exact finite Collatz counterexample and corridor-candidate scanner"
    )
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--number", type=int, help="check one supplied positive integer")
    source.add_argument("--random-bits", type=int, help="sample odd starts of this bit length")
    source.add_argument("--starts-file", type=Path, help="text file containing one odd start per line")
    parser.add_argument("--start", type=int, default=3, help="first exhaustive start")
    parser.add_argument("--stop", type=int, default=1_000_000, help="last exhaustive start")
    parser.add_argument("--samples", type=int, default=10_000, help="random sample count")
    parser.add_argument("--seed", type=int, default=0xC011A72)
    parser.add_argument("--max-steps", type=int, default=10_000)
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 1))
    parser.add_argument("--chunk-size", type=int, default=128)
    parser.add_argument(
        "--corridor-c",
        type=float,
        default=C_DOUBLE_STAR,
        help=(
            "logarithmic-corridor coefficient; defaults to the paper's "
            f"improved c__={C_DOUBLE_STAR:.15f}"
        ),
    )
    parser.add_argument("--corridor-B", type=float, default=0.0)
    parser.add_argument(
        "--factor-length",
        type=int,
        default=12,
        help="parity factor length replayed only for retained candidates; 0 disables",
    )
    parser.add_argument("--keep-top", type=int, default=20)
    parser.add_argument("--progress-every", type=int, default=100_000)
    parser.add_argument("--stop-on-counterexample", action="store_true")
    parser.add_argument(
        "--output", type=Path, default=Path("output/collatz_counterexample_scan.json")
    )
    return parser


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()
    if args.start < 1 or args.stop < args.start:
        parser.error("require 1 <= --start <= --stop")
    if args.samples < 1 or args.max_steps < 1:
        parser.error("--samples and --max-steps must be positive")
    if args.workers < 1 or args.chunk_size < 1 or args.keep_top < 1:
        parser.error("worker, chunk, and ranking limits must be positive")
    if args.corridor_c < 0 or args.corridor_B < 0:
        parser.error("corridor parameters must be nonnegative")
    try:
        return run_scan(args)
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    raise SystemExit(main())
