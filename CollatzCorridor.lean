import Mathlib

/-!
# Machine-checked lemmas for logarithmic critical corridors

This file formalizes the exact finite inequalities used at the two delicate
points of the logarithmic-corridor argument:

* the shortcut-time indexing inside one accelerated block, which gives the
  stronger bound `0 ≤ rho` (not merely `-1 ≤ rho`);
* the fact that binary entropy is maximized at the *left* endpoint of an
  admissible weight interval lying in `[1/2, 1]`.

It also records the elementary state-size and finite counting contradictions
used by the proof, together with the finite algebraic core of the
record-excursion normal form.  It additionally checks the finite algebraic
identities behind the Bernstein--Lagarias top-gap discussion: the normalized
finite iterate, the sign of an evaluated periodic geometric tail, the exact
real/2-adic scale compensation, the elementary top-gap subtraction, and the
finite consequences of a nonnegative top-gap carry.  It also checks the
parameter choice used by the low-factor-entropy extension beyond the scalar
threshold `c_*`.  A
final group of lemmas checks the finite
periodic-window algebra used by the rare-event section: a union of `M` classes
modulo `Q` contributes at most one incomplete period, the period error is
absorbed once the interval length is at least `Q`, and a positive Cramer rate
produces a strict power-saving exponent.  The asymptotic factor-complexity and
probabilistic theorems themselves are not asserted here; formalizing them
requires separate developments of the parity congruence theorem, geometric
valuation law, Chernoff bound, and binomial-tail asymptotics.
-/

namespace CollatzCorridor

open Finset Set

/-! ## Correct shortcut-time indexing -/

/-- Inside an accelerated block, after the initial odd shortcut step has been
counted, the discrepancy is `-S + alpha - u`.  If `u < k` and
`k = alpha + Snext - S`, then noncrossing at the next accelerated time forces
this discrepancy to be nonnegative. -/
theorem rho_inside_block_nonnegative
    (alpha S Snext : ℝ) (k u : ℕ)
    (hSnext : Snext ≤ 0)
    (hk : (k : ℝ) = alpha + Snext - S)
    (hu : u < k) :
    0 ≤ -S + alpha - u := by
  have hsucc : u + 1 ≤ k := Nat.succ_le_iff.mpr hu
  have hsucc' : (u : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast hsucc
  have hu' : (u : ℝ) ≤ (k : ℝ) - 1 := by linarith
  linarith

/-- At the last shortcut time before the next accelerated odd value, the same
discrepancy is exactly `1 - Snext`. -/
theorem rho_last_inside_block
    (alpha S Snext : ℝ) (k : ℕ) (hkpos : 0 < k)
    (hk : (k : ℝ) = alpha + Snext - S) :
    -S + alpha - ((k - 1 : ℕ) : ℝ) = 1 - Snext := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  rw [hcast]
  linarith

/-- At an accelerated time the shortcut discrepancy is `-S`, hence is
nonnegative on the noncrossing side `S ≤ 0`. -/
theorem rho_at_accelerated_time_nonnegative (S : ℝ) (hS : S ≤ 0) :
    0 ≤ -S := by
  linarith

/-! ## State-size inequality -/

/-- If every additive shortcut contribution is at most half of the current
multiplicative scale, then their sum is bounded by `t/2` times that scale.
This is the finite algebraic estimate behind
`T^t(n) ≤ 2^rho (n + t/2)`. -/
theorem shortcut_additive_sum_bound
    (t : ℕ) (scale : ℝ) (term : Fin t → ℝ)
    (hterm : ∀ i, term i ≤ scale / 2) :
    (∑ i, term i) ≤ (t : ℝ) * scale / 2 := by
  calc
    (∑ i, term i) ≤ ∑ _i : Fin t, scale / 2 :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (t : ℝ) * scale / 2 := by simp [mul_div_assoc]

/-- Substituting the additive bound into an affine shortcut iterate gives the
state-size estimate used in the corridor argument. -/
theorem shortcut_state_bound
    (t : ℕ) (n x scale additive : ℝ)
    (hidentity : x = scale * n + additive)
    (hadditive : additive ≤ (t : ℝ) * scale / 2) :
    x ≤ scale * (n + (t : ℝ) / 2) := by
  rw [hidentity]
  nlinarith

/-! ## Entropy endpoint -/

/-- We use entropy in bits rather than nats. -/
noncomputable def binEntropy₂ (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- Binary entropy in bits is strictly decreasing on `[1/2, 1]`. -/
theorem binEntropy₂_strictAntiOn :
    StrictAntiOn binEntropy₂ (Icc (2 : ℝ)⁻¹ 1) := by
  intro x hx y hy hxy
  dsimp [binEntropy₂]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictAntiOn hx hy hxy) (Real.log_pos (by norm_num))

/-- Therefore, on any admissible frequency interval wholly to the right of
`1/2`, the entropy maximum occurs at the left endpoint. -/
theorem binEntropy₂_le_left_endpoint
    {a b x : ℝ}
    (ha : 1 / 2 ≤ a) (hab : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 1) :
    binEntropy₂ x ≤ binEntropy₂ a := by
  by_cases hax : a = x
  · simp [hax]
  · have halt : a < x := lt_of_le_of_ne hab hax
    apply (binEntropy₂_strictAntiOn ?_ ?_ halt).le
    · simpa [one_div] using (show a ∈ Icc (1 / 2 : ℝ) 1 from
        ⟨ha, hab.trans (hxb.trans hb)⟩)
    · simpa [one_div] using (show x ∈ Icc (1 / 2 : ℝ) 1 from
        ⟨ha.trans hab, hxb.trans hb⟩)

/-! ## Finite anti-clustering skeleton -/

/-- A finite family cannot simultaneously have a lower cardinality bound and
a strictly smaller upper cardinality bound.  This small lemma is used after
the dynamical and entropy estimates have produced their respective counts. -/
theorem finite_factor_count_contradiction
    {α : Type*} [Fintype α] (lower upper : ℕ)
    (hlower : lower ≤ Fintype.card α)
    (hupper : Fintype.card α ≤ upper)
    (hgap : upper < lower) : False := by
  omega

/-! ## Quantitative exponent bookkeeping -/

/-- The exponent obtained from the finite state window can be written in the
two equivalent forms used in the paper. -/
theorem quantitative_exponent_identity (c lambda : ℝ) (hlambda : lambda ≠ 0) :
    (1 - c * lambda) / lambda = 1 / lambda - c := by
  field_simp

/-- The state-window condition `lambda * (1+c) < 1` makes the resulting
least-representative exponent strictly larger than one. -/
theorem quantitative_exponent_gt_one
    (c lambda : ℝ) (hlambda : 0 < lambda)
    (hwindow : lambda * (1 + c) < 1) :
    1 < 1 / lambda - c := by
  have hpos : 0 < lambda := hlambda
  have hdiv : 1 + c < 1 / lambda := by
    apply (lt_div_iff₀ hpos).2
    simpa [mul_comm] using hwindow
  linarith

/-- If the factor-entropy rate `h` lies below the state-window ceiling
`1 / (1+c)`, one can choose an intermediate exponential window `lambda`.
This is the finite real-algebra step in the low-entropy corridor theorem; the
factor-complexity asymptotics are intentionally kept separate. -/
theorem choose_low_entropy_window
    (c h : ℝ) (hc : 0 ≤ c) (hh : h < 1 / (1 + c)) :
    ∃ lambda : ℝ, h < lambda ∧ lambda * (1 + c) < 1 := by
  let u : ℝ := 1 / (1 + c)
  have hden : 0 < 1 + c := by linarith
  have hhu : h < u := by simpa [u] using hh
  refine ⟨(h + u) / 2, ?_, ?_⟩
  · linarith
  · have hmid : (h + u) / 2 < u := by linarith
    have hmul := mul_lt_mul_of_pos_right hmid hden
    calc
      ((h + u) / 2) * (1 + c) < u * (1 + c) := hmul
      _ = 1 := by
        dsimp [u]
        field_simp

/-! ## Rare-event interval algebra -/

/-- If an interval is covered by `X / Q` complete periods and at most one
incomplete period, and each period contains `M` admissible residues, then the
cross-multiplied count is bounded by `M * (X + Q)`.  The dynamical input that a
noncrossing prefix is periodic modulo a power of two is deliberately separate
from this finite arithmetic lemma. -/
theorem periodic_window_crossmul
    (N M X Q : ℕ)
    (hN : N ≤ (X / Q + 1) * M) :
    N * Q ≤ M * (X + Q) := by
  calc
    N * Q ≤ ((X / Q + 1) * M) * Q := Nat.mul_le_mul_right Q hN
    _ = M * ((X / Q) * Q + Q) := by ring
    _ ≤ M * (X + Q) := by
      exact Nat.mul_le_mul_left M
        (Nat.add_le_add_right (Nat.div_mul_le_self X Q) Q)

/-- On intervals at least one period long, the additive one-period error costs
at most a factor of two. -/
theorem interval_bound_absorb_period_error
    (N μ X Q : ℝ)
    (hμ : 0 ≤ μ) (hQX : Q ≤ X)
    (hN : N ≤ μ * (X + Q)) :
    N ≤ 2 * μ * X := by
  have hmul : μ * Q ≤ μ * X := mul_le_mul_of_nonneg_left hQX hμ
  nlinarith

/-- Specializing the preceding lemma to density
`exp (-I*r) / 2` gives the large-scale pointwise interval estimate used in the
paper.  This theorem checks the algebraic specialization, not the Chernoff
estimate supplying that density. -/
theorem exponential_interval_bound
    (N X Q I : ℝ) (r : ℕ)
    (hQX : Q ≤ X)
    (hN : N ≤ (Real.exp (-I * (r : ℝ)) / 2) * (X + Q)) :
    N ≤ Real.exp (-I * (r : ℝ)) * X := by
  have hμ : 0 ≤ Real.exp (-I * (r : ℝ)) / 2 := by positivity
  have hlarge := interval_bound_absorb_period_error
    N (Real.exp (-I * (r : ℝ)) / 2) X Q hμ hQX hN
  calc
    N ≤ 2 * (Real.exp (-I * (r : ℝ)) / 2) * X := hlarge
    _ = Real.exp (-I * (r : ℝ)) * X := by ring

/-- Adding further counterexample attributes can only decrease the finite
candidate count. -/
theorem constrained_subfamily_card_le
    {γ : Type*} [DecidableEq γ]
    (constrained noncrossing : Finset γ)
    (hsub : constrained ⊆ noncrossing) :
    constrained.card ≤ noncrossing.card := by
  exact Finset.card_le_card hsub

/-- A positive large-deviation rate gives an exponent strictly below one in
the power-saving count `X^(1-I/log 3)`. -/
theorem power_saving_exponent_lt_one
    (I : ℝ) (hI : 0 < I) :
    1 - I / Real.log 3 < 1 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hquot : 0 < I / Real.log 3 := div_pos hI hlog
  linarith

/-! ## Record-low excursions -/

/-- A record-to-record block can enter a new strict minimum only through a
valuation-one step.  Here `R` is the nonnegative relative discrepancy just
before the last step, and `R + k - alpha < 0` says that the last step crosses
below the preceding record level. -/
theorem record_last_valuation_eq_one
    (alpha R : ℝ) (k : ℕ)
    (halpha2 : alpha < 2)
    (hR : 0 ≤ R) (hkpos : 0 < k)
    (hend : R + (k : ℝ) - alpha < 0) :
    k = 1 := by
  have hklt : k < 2 := by
    by_contra hnot
    have hk2 : 2 ≤ k := by omega
    have hk2real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  omega

/-- Once the final valuation is one, the new record lies at most
`alpha - 1` below the preceding record. -/
theorem record_endpoint_drop_bounds
    (alpha R : ℝ) (hR : 0 ≤ R)
    (hend : R + 1 - alpha < 0) :
    -(alpha - 1) ≤ R + 1 - alpha ∧ R + 1 - alpha < 0 := by
  constructor <;> linarith

/-- A nontrivial record excursion starts with valuation at least two: its
first relative discrepancy cannot be nonnegative after a valuation-one
step when `alpha > 1`. -/
theorem record_nontrivial_first_valuation_ge_two
    (alpha : ℝ) (k : ℕ)
    (halpha : 1 < alpha)
    (hfirst : 0 ≤ (k : ℝ) - alpha) :
    2 ≤ k := by
  by_contra hnot
  have hk : k ≤ 1 := by omega
  have hkreal : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  linarith

/-- The valuation-one accelerated identity implies that every newly entered
record state is congruent to `-1` modulo three. -/
theorem valuation_one_endpoint_mod_three
    (nprev nnext : ℕ)
    (hstep : 2 * nnext = 3 * nprev + 1) :
    3 ∣ nnext + 1 := by
  have hdiv : 3 ∣ 2 * (nnext + 1) := by
    refine ⟨nprev + 1, ?_⟩
    omega
  exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) hdiv)

/-- The endpoint affine formula is strictly expanding when its multiplicative
factor exceeds one and its additive history is nonnegative. -/
theorem record_endpoint_strict_growth
    (factor n P : ℝ)
    (hfactor : 1 < factor) (hn : 0 < n) (hP : 0 ≤ P) :
    n < factor * (n + P / 3) := by
  have hbase : n ≤ n + P / 3 := by linarith
  have hmul : n < factor * n := by nlinarith
  have hfactor0 : 0 < factor := lt_trans (by norm_num) hfactor
  nlinarith

/-- Global noncrossing at a point inside an excursion is exactly the bound
that the relative excursion height does not exceed the inherited depth. -/
theorem relative_height_le_inherited_depth
    (depth relative : ℝ)
    (hglobal : -depth + relative ≤ 0) :
    relative ≤ depth := by
  linarith

/-! ## Bernstein--Lagarias finite algebra -/

/-- The accelerated finite-iterate identity
`3^r * n₀ + A = 2^K * nᵣ` rearranges, over the reals, to the normalized
identity used for the truncated Bernstein series.  This is only the finite
algebraic step; no infinite 2-adic series is asserted here. -/
theorem finite_iterate_rearrangement
    (n₀ nᵣ A : ℝ) (K r : ℕ)
    (hidentity : (3 : ℝ) ^ r * n₀ + A = (2 : ℝ) ^ K * nᵣ) :
    n₀ + A / (3 : ℝ) ^ r = (2 : ℝ) ^ K * nᵣ / (3 : ℝ) ^ r := by
  have hthree : (3 : ℝ) ^ r ≠ 0 := by positivity
  field_simp
  linarith

/-- After an eventually periodic noncrossing tail has been evaluated as a
geometric series, its contribution is positive in the real embedding.  The
minus sign in Bernstein's inverse formula therefore makes the represented
rational number negative. -/
theorem periodic_geometric_inverse_negative
    (initial block ratio : ℝ)
    (hinitial : 0 ≤ initial) (hblock : 0 < block)
    (_hratio0 : 0 ≤ ratio) (hratio1 : ratio < 1) :
    -(initial + block / (1 - ratio)) < 0 := by
  have hden : 0 < 1 - ratio := by linarith
  have htail : 0 < block / (1 - ratio) := div_pos hblock hden
  linarith

/-- Exact scale compensation behind the failed elementary product-formula
route: the 2-adic scale `1 / 2^K` times the next real summand
`2^K / 3^(r+1)` is exactly `1 / 3^(r+1)`. -/
theorem adelic_balance_identity (K r : ℕ) :
    (1 / (2 : ℝ) ^ K) * ((2 : ℝ) ^ K / (3 : ℝ) ^ (r + 1)) =
      1 / (3 : ℝ) ^ (r + 1) := by
  have htwo : (2 : ℝ) ^ K ≠ 0 := by positivity
  field_simp

/-- If a least nonnegative residue lies a fixed positive distance `n` below
the modulus `M`, then its top gap is exactly `n`.  The dynamical assertion
that such gaps cannot stabilize is deliberately *not* claimed here. -/
theorem top_gap_from_fixed_residue
    (M n residue : ℕ)
    (hnM : n ≤ M) (hresidue : residue = M - n) :
    M - residue = n := by
  omega

/-- Once the modular lifting step has produced a nonnegative carry `d`, the
next top gap is at least the current one.  The existence of such a carry comes
from the congruence of successive top gaps modulo the previous power of two;
this theorem checks its order-theoretic consequence. -/
theorem top_gap_carry_monotone
    (gap next modulus carry : ℕ)
    (hstep : next = gap + carry * modulus) :
    gap ≤ next := by
  omega

/-- A positive carry raises the next top gap at least to the previous modulus.
This is the finite inequality behind the conditional late-carry exponential
criterion in the paper. -/
theorem positive_carry_forces_modulus
    (gap next modulus carry : ℕ)
    (hcarry : 0 < carry)
    (hstep : next = gap + carry * modulus) :
    modulus ≤ next := by
  have hone : 1 ≤ carry := hcarry
  calc
    modulus = 1 * modulus := by simp
    _ ≤ carry * modulus := Nat.mul_le_mul_right modulus hone
    _ ≤ gap + carry * modulus := by omega
    _ = next := hstep.symm

/-- Combining a late positive carry with a lower bound on the accumulated
power of two gives the corresponding exponential-scale lower bound. -/
theorem late_carry_power_lower
    (gap next modulus carry i : ℕ)
    (hpow : 2 ^ i ≤ modulus)
    (hcarry : 0 < carry)
    (hstep : next = gap + carry * modulus) :
    2 ^ i ≤ next := by
  exact hpow.trans (positive_carry_forces_modulus gap next modulus carry hcarry hstep)

end CollatzCorridor
