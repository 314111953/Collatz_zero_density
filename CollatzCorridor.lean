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

The extension section also records the finite threshold algebra behind the
global-average refinement and the dynamic harmonic-packing constant
`237/2816`.  The finite residue-window injection and the exact Abel
summation identity are formalized below.  The remaining asymptotic input is
isolated as an explicit integral/counting hypothesis; it is not silently
assumed as a theorem about Collatz trajectories.  The proposed two-step
coefficient `4401/54272` is checked only arithmetically below; its dynamical
compression estimate remains conditional.  Ambient logarithmic-density input
does not automatically imply a harmonic estimate along one fixed orbit.

The unconditional `gcd(n,6)=1` baseline is also recorded arithmetically:
the density factor `1/3` for the coprime-to-six states and the factor `1/3`
from the summand give the coefficient `1/9`. The corresponding harmonic
asymptotic still requires the elementary residue-counting/Abel argument in
the surrounding paper; it is not claimed here as a completed asymptotic
formalization.

The exceptional-set extension is likewise separated into a finite algebraic
interface and its missing dynamical input. The contraction lemma below turns
`δ ≤ ε + κ δ`, with `κ < 1`, into `δ ≤ ε/(1-κ)`. The two geometric branch
identities record the parity-restricted inverse scales: the even branches sum
to `1` and the odd first-descent branches beginning at valuation `3` sum to
`1/2`. No uniform contraction for arbitrary sets, or for the exceptional set
itself, is asserted.
-/

namespace CollatzCorridor

open Finset Set MeasureTheory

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

/-! ## Global-average threshold and harmonic-packing bookkeeping -/

/-- If the entropy rate `h` is positive and `c` lies strictly below
`1/h - 1`, there is a window exponent `lambda` strictly above `h` while
still satisfying the state-size condition `lambda * (1+c) < 1`.  This is
the finite real-algebra step behind the improved threshold
`c__ = 1 / H₂(beta) - 1`. -/
theorem choose_average_entropy_window
    (c h : ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hcstar : c < 1 / h - 1) :
    ∃ lambda : ℝ, h < lambda ∧ lambda * (1 + c) < 1 := by
  have hden : 0 < 1 + c := by linarith
  have hadd : c + 1 < 1 / h := by linarith
  have hmul : (c + 1) * h < 1 := by
    exact (lt_div_iff₀ hh).mp hadd
  have hupper : h < 1 / (1 + c) := by
    apply (lt_div_iff₀ hden).2
    nlinarith [hmul]
  exact choose_low_entropy_window c h hc hupper

/-- The strict average threshold and the harmonic-packing threshold differ by
the packing exponent.  This identity is used when passing from `c__` to
`c_max`. -/
theorem dynamic_threshold_decomposition
    (h : ℝ) (hh : h ≠ 0) :
    1 / h - 237 / 2816 = (1 / h - 1) + (1 - 237 / 2816) := by
  ring

/-- The numerical packing coefficient is strictly below one.  The analytic
proof of the coefficient `237/2816` is supplied in the paper. -/
theorem harmonic_packing_constant_lt_one :
    (0 : ℝ) < 237 / 2816 ∧ (237 : ℝ) / 2816 < 1 := by
  constructor <;> norm_num

/-- A finite average cannot be simultaneously at least `beta-eps` and at
most `beta-delta+eps'` once the two error terms are smaller than `delta`.
This is the finite contradiction used by the windowed global-average lemma. -/
theorem global_average_finite_contradiction
    (beta delta eps eps' average : ℝ)
    (hdelta : 0 < delta)
    (heps : eps + eps' < delta)
    (hlower : beta - eps ≤ average)
    (hupper : average ≤ beta - delta + eps') :
    False := by
  linarith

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

/-! ## Exact residue-window counting -/

/-- A set of residues modulo `Q` contributes at most one lift for each
quotient in `0,...,X/Q`.  The proof is the injective map
`n ↦ (n % Q, n / Q)`, using `Nat.mod_add_div`; no equidistribution
assumption is involved. -/
theorem residue_window_card_bound
    (R : Finset ℕ) (Q X : ℕ) (hQ : 0 < Q) :
    ((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card ≤
      R.card * (X / Q + 1) := by
  let A : Finset ℕ := (Finset.range (X + 1)).filter (fun n => n % Q ∈ R)
  let f : ℕ → ℕ × ℕ := fun n => (n % Q, n / Q)
  have hmap : Set.MapsTo f (↑A : Set ℕ)
      (↑(R ×ˢ Finset.range (X / Q + 1)) : Set (ℕ × ℕ)) := by
    intro n hn
    have hnA : n ∈ A := hn
    have hnrange : n ∈ Finset.range (X + 1) := by
      exact (Finset.mem_filter.mp hnA).1
    have hnR : n % Q ∈ R := (Finset.mem_filter.mp hnA).2
    have hnX : n ≤ X := by
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hnrange)
    have hdiv : n / Q ≤ X / Q := Nat.div_le_div_right hnX
    exact Finset.mem_product.mpr
      ⟨hnR, Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)⟩
  have hinj : Set.InjOn f (↑A : Set ℕ) := by
    intro a ha b hb hab
    have hmod : a % Q = b % Q := congrArg Prod.fst hab
    have hdiv : a / Q = b / Q := congrArg Prod.snd hab
    calc
      a = a % Q + Q * (a / Q) := (Nat.mod_add_div a Q).symm
      _ = b % Q + Q * (b / Q) := by rw [hmod, hdiv]
      _ = b := Nat.mod_add_div b Q
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  simpa [A, Finset.card_product] using hcard

/-- The same residue-window estimate in cross-multiplied real form.  This is
the exact finite-density statement used before passing to an asymptotic rate. -/
theorem residue_window_crossmul
    (R : Finset ℕ) (Q X : ℕ) (hQ : 0 < Q) :
    (((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card : ℝ) * Q ≤
      (R.card : ℝ) * (X + Q) := by
  have hN := residue_window_card_bound R Q X hQ
  have hN' : ((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card ≤
      (X / Q + 1) * R.card := by
    simpa [Nat.mul_comm] using hN
  have hcross :=
    periodic_window_crossmul
      ((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card R.card X Q hN'
  exact_mod_cast hcross

/- The preceding exact count gives the normalized density bound
`count/X ≤ |R|/Q + |R|/X` whenever `X>0`.  Thus the only asymptotic error
is the explicit incomplete-prefix term `|R|/X`; no equidistribution claim is
hidden in this passage. -/
theorem residue_window_density_error
    (R : Finset ℕ) (Q X : ℕ) (hQ : 0 < Q) (hX : 0 < X) :
    (((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card : ℝ) / X ≤
      (R.card : ℝ) / Q + (R.card : ℝ) / X := by
  have hcross := residue_window_crossmul R Q X hQ
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hXr : 0 < (X : ℝ) := by exact_mod_cast hX
  calc
    (((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card : ℝ) / X =
        (((Finset.range (X + 1)).filter (fun n => n % Q ∈ R)).card : ℝ) * Q /
          ((X : ℝ) * Q) := by
      field_simp
    _ ≤ (R.card : ℝ) * (X + Q) / ((X : ℝ) * Q) := by
      exact div_le_div_of_nonneg_right hcross (by positivity)
    _ = (R.card : ℝ) / Q + (R.card : ℝ) / X := by
      field_simp

/-! ## Abel summation and the harmonic term -/

/-- The reciprocal derivative is integrable on every interval `[1,m]`. -/
theorem deriv_inv_integrable (m : ℕ) :
    IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc (1 : ℝ) m) := by
  have hpow : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc (1 : ℝ) m) :=
    continuousOn_id.pow 2
  have hne : ∀ x ∈ Set.Icc (1 : ℝ) m, x ^ 2 ≠ 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact pow_ne_zero 2 hx0
  have hcont : ContinuousOn (fun x : ℝ => -1 / x ^ 2)
      (Set.Icc (1 : ℝ) m) := by
    exact continuousOn_const.div₀ hpow hne
  have hint : IntegrableOn (fun x : ℝ => -1 / x ^ 2)
      (Set.Icc (1 : ℝ) m) := hcont.integrableOn_Icc
  apply hint.congr_fun (hs := measurableSet_Icc)
  intro x hx
  have hx0 : x ≠ 0 := by
    have := hx.1
    linarith
  have hd := (hasDerivAt_id x).inv hx0
  have hde : deriv (fun x : ℝ => x⁻¹) x = -1 / x ^ 2 := by
    change deriv (id⁻¹) x = -1 / x ^ 2
    rw [hd.deriv]
    simp [div_eq_mul_inv]
  exact hde.symm

/-- Exact finite Abel summation for reciprocal weights.  The coefficient
sequence `c` may be an indicator of a residue-selected state set. -/
theorem abel_reciprocal_formula
    (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = 0) :
    (∑ k ∈ Icc 0 m, (k : ℝ)⁻¹ * c k) =
      (m : ℝ)⁻¹ * (∑ k ∈ Icc 0 m, c k) -
        ∫ t in Set.Ioc (1 : ℝ) m, deriv (fun x : ℝ => x⁻¹) t *
          ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  exact sum_mul_eq_sub_integral_mul₀' c hc m
    (by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((hasDerivAt_id t).inv ht0).differentiableAt)
    (deriv_inv_integrable m)

/-- Abel's formula with the asymptotic part isolated as a hypothesis.  If a
residue-density argument proves `hIntegral`, this theorem immediately turns
it into the logarithmic harmonic bound used in the paper. -/
theorem abel_reciprocal_upper_bound
    (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = 0)
    (C A B : ℝ)
    (hC : (∑ k ∈ Icc 0 m, c k) ≤ C)
    (hIntegral :
      -(∫ t in Set.Ioc (1 : ℝ) m, deriv (fun x : ℝ => x⁻¹) t *
          ∑ k ∈ Icc 0 ⌊t⌋₊, c k) ≤ A * Real.log (m : ℝ) + B) :
    (∑ k ∈ Icc 0 m, (k : ℝ)⁻¹ * c k) ≤
      C / (m : ℝ) + A * Real.log (m : ℝ) + B := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum := abel_reciprocal_formula m hm c hc
  rw [hsum]
  have hdiv : (m : ℝ)⁻¹ * (∑ k ∈ Icc 0 m, c k) ≤ C / (m : ℝ) := by
    have hinv : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hmR)
    have hmul := mul_le_mul_of_nonneg_right hC hinv
    convert hmul using 1 <;> simp [div_eq_mul_inv, mul_comm]
  nlinarith

/-- The Abel coefficient produced by the residue-compression calculation. -/
theorem harmonic_packing_coefficient_identity :
    (711 : ℝ) / (3 * 2816) = 237 / 2816 := by
  ring

/-! The unconditional coprime-to-six baseline has coefficient `1/9`.
These are the finite arithmetic identities behind the paper's proved
baseline; the associated asymptotic harmonic estimate is not asserted by
these lemmas alone. -/
theorem gcd6_harmonic_coefficient_identity :
    (1 : ℝ) / (3 * 3) = 1 / 9 := by
  norm_num

theorem gcd6_threshold_decomposition
    (h : ℝ) (hh : h ≠ 0) :
    1 / h - 1 / 9 = (1 / h - 1) + 8 / 9 := by
  ring

/-! ## Conditional natural-density reduction -/

/-- The algebraic contraction step for the exceptional odd density.  The
dynamical preimage estimate is deliberately an assumption in the paper. -/
theorem exceptional_density_contraction
    (δ ε κ : ℝ) (hε : 0 ≤ ε) (hκ : κ < 1)
    (hineq : δ ≤ ε + κ * δ) :
    δ ≤ ε / (1 - κ) := by
  have hden : 0 < 1 - κ := by linarith
  apply (le_div_iff₀ hden).2
  nlinarith

/-- The finite geometric sum for the even valuation branches
`k = 2,4,...,2k`.  Its limit is the scale factor `1` used in the
anti-clustering discussion. -/
theorem even_inverse_branch_scale_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, (3 : ℝ) / (2 : ℝ) ^ (2 * (j + 1))) =
      1 - ((1 : ℝ) / 4) ^ k := by
  have hterm : ∀ j : ℕ,
      (3 : ℝ) / (2 : ℝ) ^ (2 * (j + 1)) =
        (3 / 4 : ℝ) * ((1 : ℝ) / 4) ^ j := by
    intro j
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
    norm_num [pow_mul]
    have hpow : ((1 : ℝ) / 4) ^ j * (4 : ℝ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [pow_ne_zero]
    simpa [mul_comm] using hpow.symm
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc
    (3 / 4 : ℝ) * (∑ j ∈ Finset.range k, ((1 : ℝ) / 4) ^ j) =
        (∑ j ∈ Finset.range k, ((1 : ℝ) / 4) ^ j) * (1 - (1 : ℝ) / 4) := by ring
    _ = 1 - ((1 : ℝ) / 4) ^ k := geom_sum_mul_neg _ _

/-- The corresponding finite sum for odd branches beginning at `k=3`.
Its limit is `1/2`; the omitted `k=1` branch is not a first descent when
the predecessor is smaller than its image. -/
theorem odd_inverse_branch_scale_sum (k : ℕ) :
    (∑ j ∈ Finset.range k, (3 : ℝ) / (2 : ℝ) ^ (2 * (j + 1) + 1)) =
      (1 / 2 : ℝ) * (1 - ((1 : ℝ) / 4) ^ k) := by
  have hterm : ∀ j : ℕ,
      (3 : ℝ) / (2 : ℝ) ^ (2 * (j + 1) + 1) =
        (3 / 8 : ℝ) * ((1 : ℝ) / 4) ^ j := by
    intro j
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_add]
    norm_num [pow_mul]
    have hpow : ((1 : ℝ) / 4) ^ j * (4 : ℝ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [pow_ne_zero]
    simpa [mul_comm] using hpow.symm
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc
    (3 / 8 : ℝ) * (∑ j ∈ Finset.range k, ((1 : ℝ) / 4) ^ j) =
        (1 / 2 : ℝ) * ((∑ j ∈ Finset.range k, ((1 : ℝ) / 4) ^ j) *
          (1 - (1 : ℝ) / 4)) := by ring
    _ = (1 / 2 : ℝ) * (1 - ((1 : ℝ) / 4) ^ k) := by
      rw [geom_sum_mul_neg]

/-- Doubling preserves the exceptional property at the level of densities;
this identity records the normalization used for odd starts. -/
theorem odd_density_normalization (δ : ℝ) :
    2 * (δ / 2) = δ := by
  ring

/-- Arithmetic check for the proposed two-step packing coefficient.  This
does not formalize the dynamical transfer/compression estimate that would be
needed to use the coefficient for every injective trajectory. -/
theorem proposed_two_step_harmonic_coefficient_identity :
    (13203 : ℝ) / (3 * 54272) = 4401 / 54272 := by
  ring

/-- The corresponding conditional method-ceiling decomposition. -/
theorem proposed_two_step_threshold_decomposition
    (h : ℝ) (hh : h ≠ 0) :
    1 / h - 4401 / 54272 =
      (1 / h - 1) + (1 - 4401 / 54272) := by
  ring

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

/-! ## Finite cylinder probabilities and decay interfaces -/

open Filter

/-- A fixed first coordinate in a finite product has exactly one copy of the
second factor.  This is the finite counting form of the cylinder law. -/
theorem fixed_prefix_cardinality
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) :
    Fintype.card {x : α × β // x.1 = a} = Fintype.card β := by
  let e : {x : α × β // x.1 = a} ≃ β :=
    { toFun := fun x => x.1.2
      invFun := fun b => ⟨(a, b), by simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        rcases x with ⟨⟨a', b⟩, h⟩
        simp only [Prod.mk.injEq]
        exact ⟨h, rfl⟩
      right_inv := by intro b; rfl }
  exact Fintype.card_congr e

/-- In the uniform finite product model, fixing the first coordinate has
probability `1 / card α`. -/
theorem fixed_prefix_fraction
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [Nonempty β] (a : α) :
    (Fintype.card {x : α × β // x.1 = a} : ℝ) /
        Fintype.card (α × β) =
      1 / Fintype.card α := by
  rw [fixed_prefix_cardinality]
  simp only [Fintype.card_prod]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  have hα : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  field_simp

/-- A geometric envelope tends to zero. -/
theorem geometric_decay_tends_to_zero
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun r : ℕ => C * ρ ^ r) atTop (𝓝 0) := by
  have hp : Tendsto (fun r : ℕ => ρ ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  simpa using hp.const_mul C

/-- If a nonnegative density is bounded by a geometric envelope at every
horizon, then that density is zero. -/
theorem zero_density_of_geometric_bound
    {δ C ρ : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ r : ℕ, δ ≤ C * ρ ^ r) :
    δ = 0 := by
  by_contra hne
  have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hne)
  have hlim := geometric_decay_tends_to_zero hC hρ0 hρ1
  obtain ⟨r, hr⟩ := ((tendsto_order.1 hlim).2 δ hδpos).exists
  have hb := hbound r
  nlinarith

/-- Abstract output of a Chernoff/Markov calculation.  The Collatz-specific
valuation law and exponential-moment estimate are deliberately separate
inputs. -/
def ChernoffCertificate (P : ℕ → ℝ) : Prop :=
  ∃ C I : ℝ,
    0 ≤ C ∧ 0 < I ∧
      ∀ r : ℕ, 0 ≤ P r ∧ P r ≤ C * Real.exp (-I * r)

/-- A Chernoff certificate gives convergence of the exceptional-prefix rate
to zero. -/
theorem chernoff_certificate_tends_to_zero
    {P : ℕ → ℝ} (hP : ChernoffCertificate P) :
    Tendsto P atTop (𝓝 0) := by
  obtain ⟨C, I, hC, hI, hbound⟩ := hP
  have hρ0 : 0 ≤ Real.exp (-I) := by positivity
  have hρ1 : Real.exp (-I) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeom : Tendsto (fun r : ℕ => C * (Real.exp (-I)) ^ r) atTop (𝓝 0) :=
    geometric_decay_tends_to_zero hC hρ0 hρ1
  apply squeeze_zero'
  · intro r
    exact (hbound r).1
  · intro r
    exact (hbound r).2
  · exact hgeom

/-- If a density is bounded above by every Chernoff prefix rate, it is zero. -/
theorem chernoff_certificate_zero_density
    {P : ℕ → ℝ} (hP : ChernoffCertificate P)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdom : ∀ r : ℕ, δ ≤ P r) :
    δ = 0 := by
  obtain ⟨C, I, hC, hI, hbound⟩ := hP
  have hρ0 : 0 ≤ Real.exp (-I) := by positivity
  have hρ1 : Real.exp (-I) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  apply zero_density_of_geometric_bound hδ hC hρ0 hρ1
  intro r
  exact (hbound r).2.trans (by
    rw [← Real.rpow_natCast]
    simp [Real.exp_mul])

end CollatzCorridor
