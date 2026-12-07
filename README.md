# A Zero-Density Corridor for Potential Collatz Counterexamples

This repository accompanies **The Collatz Corridor: Logarithmic Critical
Corridors and Record Excursions in the Shortcut Collatz Map**.

The reader-facing Markdown manuscript is available as
[`collatz_logarithmic_corridor.md`](collatz_logarithmic_corridor.md). It
contains the Section 8B explanation in-line, so readers do not need to consult
an external extension file.

The paper does **not** prove the Collatz conjecture. It proves that the class
of positive integers that remain permanently on the noncrossing side of the
critical valuation line has natural density zero, with an explicit power
saving. It also excludes a concrete logarithmic corridor in which a smallest
divergent counterexample might otherwise hide.

## Main message

For the accelerated Collatz map on odd positive integers,

\[
n_{j+1}=\frac{3n_j+1}{2^{k_j}},
\qquad k_j=v_2(3n_j+1),
\]

put

\[
K_j=\sum_{i<j}k_i,
\qquad
S_j=K_j-j\log_2 3.
\]

The condition \(S_j\le 0\) means that the accumulated divisions by two have
not crossed the critical balance with multiplication by three. We call such a
prefix **noncrossing**.

The paper establishes two complementary restrictions.

1. **Zero-density rarity.** If \(\mathcal C\) denotes the positive integers
   whose accelerated orbits remain noncrossing forever, then

   \[
   \#\{n\le X:n\in\mathcal C\}
   =O\!\left(X^{1-\eta}\right),
   \qquad
   \eta=\frac{I(\log_2 3)}{\log 3}\approx0.05004.
   \]

   Thus \(\mathcal C\) has natural density zero. The estimate is a theorem
   about permanently noncrossing divergent candidates—not a proof that the
   set of all possible Collatz counterexamples is empty.

2. **Logarithmic-corridor exclusion.** The original single-block argument has
   the method threshold \(c_*=0.035856760034048669\ldots\). A global average
   over all distinct sliding blocks improves this to

   \[
   c_{**}=\frac1{H_2(\log_3 2)}-1
   =0.052680858607971387\ldots .
   \]

   The first dynamic harmonic-packing estimate for injective trajectories gives
   method threshold

   \[
   c_{\max}=\frac1{H_2(\log_3 2)}-\frac{237}{2816}
   =0.9685189267897896\ldots .
   \]

   Conditional on that trajectory-specific packing estimate, no positive orbit
   can satisfy

   \[
   -c\log_2(j+1)-B\le S_j\le0
   \]

   for every \(j\ge1\), whenever \(B\ge0\) and \(0\le c<c_{\max}\).

   Both endpoints are excluded. The value \(c_{\max}\) is a ceiling of this
   particular counting-and-packing method, not a claimed dynamical threshold;
   the packing estimate itself remains an explicit hypothesis in the formal
   interface.

Together these results say that a smallest divergent counterexample, if one
exists in this reduction, must be both exceptionally rare and structurally
wild: it must leave every excluded logarithmic strip, make arbitrarily deep
record plunges, and return through tightly constrained record excursions.

## What “density zero” does—and does not—mean

Density zero means that the proportion of qualifying candidates below \(X\)
tends to zero as \(X\to\infty\). It does **not** mean that there are no such
integers. A zero-density set may still be infinite, and it may contain an
exceptional positive integer.

The missing pointwise statement is an origin-sensitive first-atom estimate
strong enough to prove that the least positive noncrossing representative
\(L(r)\) tends to infinity. The periodic-density estimate proved in the paper
contains an additive one-period error that can still conceal a single small
residue class. Removing that error is open and would require new
Archimedean rigidity.

## Additional results

The paper also proves or derives:

- the correct shortcut-time indexing inside accelerated valuation blocks;
- a polynomial state-size bound for orbits confined to a logarithmic corridor;
- a factor-complexity lower bound and binary-entropy upper bound yielding the
  thresholds \(c_{**}\) and \(c_{\max}\);
- a low-factor-entropy extension that excludes zero-entropy parity sequences
  from every fixed logarithmic corridor;
- a record-minimum normal form for surviving noncrossing paths;
- strict record minima of \(S_j\) correspond to strict record highs of the odd
  orbit, with each new record state congruent to \(-1\pmod 3\);
- eventual periodicity is incompatible with a positive permanently
  noncrossing orbit in the Bernstein–Lagarias representation;
- exact finite carry and top-gap identities identifying the remaining
  pointwise obstruction.

## Files

- [Paper (PDF)](output/collatz_logarithmic_corridor.pdf)
- [Paper (Word)](output/collatz_logarithmic_corridor.docx)
- [Unified Lean companion](output/CollatzUnified.lean)
- [Corridor Lean companion](output/CollatzCorridor.lean) (now includes the probability and decay lemmas)
- [Local descent Lean file](output/CollatzLocal.lean)
- [Global conditional interfaces](output/CollatzGlobalInterfaces.lean)
- [Standalone probability file](output/CollatzProbability.lean) (kept as a compatibility copy)

The global interface file machine-checks the conditional zero-density
implication, while leaving the Collatz-specific anti-clustering hypothesis
explicit.

- [Paper generator](build_collatz_corridor_paper.py)
- [Unified longer manuscript](output/collatz_exact_local_and_corridor_analysis.pdf)
- [Counterexample-candidate scanner](collatz_counterexample_scanner.py)

## Reproducing the paper

Generate the Word manuscript:

```bash
python3 build_collatz_corridor_paper.py
```

The checked PDF and DOCX are already available in `output/`. The build script
requires Python and `python-docx`; PDF conversion additionally depends on the
document-conversion software available on the host system.

## Lean formalization

The merged Lean companion machine-checks the delicate finite algebra used by
the paper, including the shortcut-indexing inequality, entropy endpoint,
state-size algebra, finite counting contradiction, rare-event interval
algebra, finite record/carry identities, finite-cylinder counting, geometric
decay, and the abstract zero-density implication.

It does **not** formalize the complete asymptotic corridor theorem or the
Collatz-specific large-deviation input. Those require separate formal
developments of the parity-congruence theorem, binomial-tail asymptotics,
Chernoff bounds, and factor-complexity estimates.

With the included Mathlib project, the companion can be checked using:

```bash
cd NivenProof
lake env lean ../output/CollatzCorridor.lean
```

## Computational scanner

The scanner uses exact integer arithmetic. It can certify that a tested start
reaches 1 or detect an exact nontrivial cycle. Reaching a step limit produces
`UNKNOWN`, not a claim of divergence.

```bash
python3 collatz_counterexample_scanner.py \
  --number 27 --max-steps 10000 \
  --output output/collatz_check_27.json
```

The corridor statistics are search filters: they rank unusual finite
trajectories but cannot certify that an unresolved trajectory is a
counterexample. The default logarithmic coefficient is the paper's improved
`c__ = 0.05268085860797145`; use `--corridor-c` to override it. The proved
elementary harmonic baseline is `a_H = 1/9`, giving threshold
`0.9415697475...`. Reports may also include the sharper `a_H = 237/2816`
and method ceiling `c_max = 0.9685189267897896`, but those are conditional
diagnostic targets.

## Status

> **No proof of the Collatz conjecture is claimed.**

The rigorous conclusion is:

> We cannot prove that the number of Collatz counterexamples is zero. We prove
> that the permanently noncrossing candidate class containing any smallest
> divergent counterexample has density zero and that its surviving members
> must obey strong record-excursion constraints.

## Core references

1. D. J. Bernstein and J. C. Lagarias, “The 3x+1 conjugacy map,” *Canadian
   Journal of Mathematics* **48** (1996), 1154–1169.
2. J. C. Lagarias, “The 3x+1 problem and its generalizations,” *American
   Mathematical Monthly* **92** (1985), 3–23.
3. R. Terras, “A stopping time problem on the positive integers,” *Acta
   Arithmetica* **30** (1976), 241–252.
4. T. Tao, “Almost all orbits of the Collatz map attain almost bounded values,”
   *Forum of Mathematics, Pi* **10** (2022), e12.
