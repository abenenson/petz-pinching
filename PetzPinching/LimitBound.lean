import PetzPinching.LimitFamily

/-! # A rational upper bound on the limiting good fraction

Tools for bounding `limitFraction ρ` from above by rational arithmetic:

* `arcsin_le_chord`: chords of the convex arcsine through `(1/2, π/6)` and `(1, π/2)`.
* `entropySeries_le_negEntropy`: `p log p + q log q ≥ -log 2 + Σ_{k<K} u^{2k+2}/((2k+2)(2k+1))`
  with `u = 2p - 1`, the partial sums of the binary relative entropy to the uniform law.
* `limitRatio_le_piece`: on a latitude interval `[a, b]`, the cutoff `m_ρ` is at most an explicit
  constant, given rational side conditions.
-/

noncomputable section
open Set Real MeasureTheory
namespace PetzPinching

/-- Chords of the convex arcsine on `[0, 1/2]` and `[1/2, 1]`. -/
theorem arcsin_le_chord {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    arcsin x ≤ π * max (x / 3) (2 * x / 3 - 1 / 6) := by
  have hpi := pi_pos
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  rcases le_total x (1 / 2) with h | h
  · have hθ : π * (x / 3) ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    have key : x ≤ sin (π * (x / 3)) := by
      have hc := hconc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, hpi.le⟩)
        (show π / 6 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
        (show (0 : ℝ) ≤ 1 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x by linarith)
        (by ring : (1 - 2 * x) + 2 * x = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_six] at hc
      rw [show 2 * x * (π / 6) = π * (x / 3) by ring] at hc
      linarith
    calc arcsin x ≤ π * (x / 3) := (arcsin_le_iff_le_sin ⟨by linarith, hx1⟩ hθ).mpr key
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hpi.le
  · have hθ : π * (2 * x / 3 - 1 / 6) ∈ Icc (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
    have key : x ≤ sin (π * (2 * x / 3 - 1 / 6)) := by
      have hc := hconc.2 (show π / 6 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
        (show π / 2 ∈ Icc 0 π from ⟨by positivity, by linarith⟩)
        (show (0 : ℝ) ≤ 2 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x - 1 by linarith)
        (by ring : (2 - 2 * x) + (2 * x - 1) = 1)
      simp only [smul_eq_mul, sin_pi_div_six, sin_pi_div_two] at hc
      rw [show (2 - 2 * x) * (π / 6) + (2 * x - 1) * (π / 2) = π * (2 * x / 3 - 1 / 6) by ring]
        at hc
      linarith
    calc arcsin x ≤ π * (2 * x / 3 - 1 / 6) := (arcsin_le_iff_le_sin ⟨by linarith, hx1⟩ hθ).mpr key
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hpi.le

/-- The clipped arcsine at a value in `[0, M]` is at most `π c` when `c` dominates the chord
bound at `M`, or when `c ≥ 1/2`. -/
theorem arcsin_min_le {x M c : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hc : (M ≤ 1 ∧ M / 3 ≤ c ∧ 2 * M / 3 - 1 / 6 ≤ c) ∨ 1 / 2 ≤ c) :
    arcsin (min 1 x) ≤ π * c := by
  rcases hc with ⟨hM, h1, h2⟩ | hc
  · rw [min_eq_right (hxM.trans hM)]
    refine (arcsin_le_chord hx0 (hxM.trans hM)).trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
    exact max_le (by linarith) (by linarith)
  · exact (arcsin_le_pi_div_two _).trans (by nlinarith [pi_pos])

/-- Partial sums `Σ_{k<K} u^{2k+2} / ((2k+2)(2k+1))` of the series of
`((1+u) log (1+u) + (1-u) log (1-u)) / 2`. -/
def entropySeries (K : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, u ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 1))

theorem entropySeries_nonneg (K : ℕ) (u : ℝ) : 0 ≤ entropySeries K u :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg (Even.pow_nonneg ⟨k + 1, by ring⟩ u) (by positivity)

/-- The partial sums increase with `u²`. -/
theorem entropySeries_mono (K : ℕ) {u v : ℝ} (h : u ^ 2 ≤ v ^ 2) :
    entropySeries K u ≤ entropySeries K v :=
  Finset.sum_le_sum fun k _ ↦ by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    gcongr

private theorem hasDerivAt_entropyGap (K : ℕ) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w ↦ (1 + w) * log (1 + w) + (1 - w) * log (1 - w) - 2 * entropySeries K w)
      (log (1 + v) - log (1 - v) -
        ∑ k ∈ Finset.range K, 2 * (1 / (2 * (k : ℝ) + 1)) * v ^ (2 * k + 1)) v := by
  have h1 : 0 < 1 + v := by linarith [hv.1]
  have h2 : 0 < 1 - v := by linarith [hv.2]
  have da : HasDerivAt (fun w ↦ (1 + w) * log (1 + w)) (log (1 + v) + 1) v := by
    have e1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 v := (hasDerivAt_id' v).const_add 1
    convert e1.mul (e1.log h1.ne') using 1
    field_simp
  have db : HasDerivAt (fun w ↦ (1 - w) * log (1 - w)) (-log (1 - v) - 1) v := by
    have e1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) v := by
      simpa using (hasDerivAt_id' v).const_sub 1
    convert e1.mul (e1.log h2.ne') using 1
    field_simp
    ring
  have ds : HasDerivAt (fun w ↦ entropySeries K w)
      (∑ k ∈ Finset.range K, v ^ (2 * k + 1) / (2 * k + 1)) v := by
    unfold entropySeries
    apply HasDerivAt.fun_sum
    intro k _
    have e := (hasDerivAt_pow (2 * k + 2) v).div_const ((2 * (k : ℝ) + 2) * (2 * k + 1))
    convert e using 1
    push_cast
    field_simp
  convert (da.add db).sub (ds.const_mul 2) using 1
  rw [Finset.mul_sum]
  have : ∑ k ∈ Finset.range K, 2 * (1 / (2 * (k : ℝ) + 1)) * v ^ (2 * k + 1) =
      ∑ k ∈ Finset.range K, 2 * (v ^ (2 * k + 1) / (2 * k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this]
  ring

/-- **Series lower bound for the binary relative entropy to the uniform law.** -/
theorem two_entropySeries_le {K : ℕ} {u : ℝ} (hu : |u| < 1) :
    2 * entropySeries K u ≤ (1 + u) * log (1 + u) + (1 - u) * log (1 - u) := by
  let ψ : ℝ → ℝ := fun w ↦
    (1 + w) * log (1 + w) + (1 - w) * log (1 - w) - 2 * entropySeries K w
  suffices h : ∀ v ∈ Ico (0 : ℝ) 1, 0 ≤ ψ v by
    rcases le_total 0 u with hu0 | hu0
    · have := h u ⟨hu0, (abs_lt.mp hu).2⟩
      simp only [ψ] at this
      linarith
    · have := h (-u) ⟨by linarith, by linarith [(abs_lt.mp hu).1]⟩
      have he : entropySeries K (-u) = entropySeries K u := by
        unfold entropySeries
        exact Finset.sum_congr rfl fun k _ ↦ by rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul,
          pow_mul, neg_sq]
      simp only [ψ, he, sub_neg_eq_add] at this
      rw [show (1 : ℝ) + -u = 1 - u by ring] at this
      linarith
  have hmono : MonotoneOn ψ (Ico 0 1) := by
    have hd (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1) := hasDerivAt_entropyGap K
      (show v ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hv.1], hv.2⟩)
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    intro v hv
    rw [interior_Ico] at hv
    rw [(hd v (Ioo_subset_Ico_self hv)).deriv, sub_nonneg]
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one
      (show |v| < 1 by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    exact sum_le_hasSum (Finset.range K) (fun k _ ↦ by have := hv.1.le; positivity) hs
  intro v hv
  have h0 : ψ 0 = 0 := by simp [ψ, entropySeries]
  rw [← h0]
  exact hmono ⟨le_rfl, zero_lt_one⟩ hv hv.1

/-- Lower bound for `p log p + q log q` by the series in `u = 2p - 1`. -/
theorem entropySeries_le_negEntropy (K : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    -log 2 + entropySeries K (2 * p - 1) ≤ p * log p + (1 - p) * log (1 - p) := by
  have hq := sub_pos.mpr hp.2
  have h := two_entropySeries_le (K := K) (u := 2 * p - 1)
    (by rw [abs_lt]; constructor <;> linarith [hp.1, hp.2])
  rw [show 1 + (2 * p - 1) = 2 * p by ring, show 1 - (2 * p - 1) = 2 * (1 - p) by ring,
    Real.log_mul two_ne_zero hp.1.ne', Real.log_mul two_ne_zero hq.ne'] at h
  nlinarith

/-- Cubic lower bound on `p^p q^q` from the entropy series. -/
theorem weight_ge_series (K : ℕ) {p S : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hS0 : 0 ≤ S)
    (hS : S ≤ entropySeries K (2 * p - 1)) :
    (1 + S + S ^ 2 / 2 + S ^ 3 / 6) / 2 ≤ p ^ p * (1 - p) ^ (1 - p) := by
  have hq := sub_pos.mpr hp.2
  have h1 : p ^ p * (1 - p) ^ (1 - p) = exp (p * log p + (1 - p) * log (1 - p)) := by
    rw [Real.rpow_def_of_pos hp.1, Real.rpow_def_of_pos hq, ← Real.exp_add]
    ring_nf
  have h2 : exp (-log 2 + S) ≤ exp (p * log p + (1 - p) * log (1 - p)) :=
    exp_le_exp.mpr ((add_le_add_right hS _).trans (entropySeries_le_negEntropy K hp))
  have h3 : exp (-log 2 + S) = exp S / 2 := by
    rw [exp_add, exp_neg, exp_log two_pos]
    ring
  have h4 : 1 + S + S ^ 2 / 2 + S ^ 3 / 6 ≤ exp S := by
    have := Real.sum_le_exp_of_nonneg hS0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rw [h1]
  linarith

/-- Quadratic lower bound on `(1 + ρ)^p` from a lower bound `ℓ` on `log (1 + ρ)` and `p ≥ a ≥ 0`. -/
theorem one_add_rpow_ge {ρ ℓ a p : ℝ} (hρ : 0 ≤ ρ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ log (1 + ρ))
    (ha : 0 ≤ a) (hap : a ≤ p) : 1 + a * ℓ + (a * ℓ) ^ 2 / 2 ≤ (1 + ρ) ^ p := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have hl := Real.log_nonneg (show 1 ≤ 1 + ρ by linarith)
  have : a * ℓ ≤ log (1 + ρ) * p := by nlinarith
  calc _ ≤ exp (a * ℓ) := Real.quadratic_le_exp_of_nonneg (by positivity)
    _ ≤ _ := exp_le_exp.mpr this

/-- **The cutoff on a latitude interval.** Rational side conditions bound `m_{σ²}` by `M` on
`[a, b]`: `Ag` dominates `p² + q² + σ² p` at both ends, `S₀` is a lower bound for the entropy
series at the point of `[a, b]` nearest to `1/2`, and `s² ≤ p q` at both ends. -/
theorem limitRatio_le_piece {σ ℓ a b u0 S0 s M Ag : ℝ} (K : ℕ) (hσ : 0 < σ)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ log (1 + σ ^ 2))
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : u0 = 0 ∨ (0 ≤ u0 ∧ u0 ≤ 2 * a - 1) ∨ (0 ≤ u0 ∧ u0 ≤ 1 - 2 * b))
    (hS0 : 0 ≤ S0) (hS : S0 ≤ entropySeries K u0)
    (hAa : a ^ 2 + (1 - a) ^ 2 + σ ^ 2 * a ≤ Ag) (hAb : b ^ 2 + (1 - b) ^ 2 + σ ^ 2 * b ≤ Ag)
    (hs0 : 0 ≤ s) (hsa : s ^ 2 ≤ a * (1 - a)) (hsb : s ^ 2 ≤ b * (1 - b))
    (hM : Ag - (1 + a * ℓ + (a * ℓ) ^ 2 / 2) * ((1 + S0 + S0 ^ 2 / 2 + S0 ^ 3 / 6) / 2) ≤
      M * (2 * σ * (1 - b) * s)) (hM0 : 0 ≤ M)
    {p : ℝ} (hp : p ∈ Icc a b) : limitRatio (σ ^ 2) p ≤ M := by
  have hp0 : 0 < p := ha.trans_le hp.1
  have hp1 : p < 1 := hp.2.trans_lt hb
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hqb : 1 - b ≤ 1 - p := by linarith [hp.2]
  have hA : p ^ 2 + (1 - p) ^ 2 + σ ^ 2 * p ≤ Ag := by
    by_cases h : 2 * (p + a) - 2 + σ ^ 2 ≤ 0
    · have e : p ^ 2 + (1 - p) ^ 2 + σ ^ 2 * p - (a ^ 2 + (1 - a) ^ 2 + σ ^ 2 * a) =
          (p - a) * (2 * (p + a) - 2 + σ ^ 2) := by ring
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.1) h
      linarith
    · have e : p ^ 2 + (1 - p) ^ 2 + σ ^ 2 * p - (b ^ 2 + (1 - b) ^ 2 + σ ^ 2 * b) =
          (p - b) * (2 * (p + b) - 2 + σ ^ 2) := by ring
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.2)
        (show 0 ≤ 2 * (p + b) - 2 + σ ^ 2 by linarith [hp.2, not_le.mp h])
      linarith
  have hu2 : u0 ^ 2 ≤ (2 * p - 1) ^ 2 := by
    rcases hu with h | ⟨h0, h⟩ | ⟨h0, h⟩
    · rw [h, zero_pow two_ne_zero]
      positivity
    · exact pow_le_pow_left₀ h0 (by linarith [hp.1]) 2
    · rw [show (2 * p - 1) ^ 2 = (1 - 2 * p) ^ 2 by ring]
      exact pow_le_pow_left₀ h0 (by linarith [hp.2]) 2
  have hW := weight_ge_series K ⟨hp0, hp1⟩ hS0 (hS.trans (entropySeries_mono K hu2))
  have hR := one_add_rpow_ge (sq_nonneg σ) hℓ0 hℓ ha.le hp.1
  have hE : (1 + a * ℓ + (a * ℓ) ^ 2 / 2) * ((1 + S0 + S0 ^ 2 / 2 + S0 ^ 3 / 6) / 2) ≤
      (1 + σ ^ 2) ^ p * (p ^ p * (1 - p) ^ (1 - p)) :=
    mul_le_mul hR hW (by positivity) (by positivity)
  have hpq : s ^ 2 ≤ p * (1 - p) := by
    by_cases h : 0 ≤ 1 - p - a
    · have e : p * (1 - p) - a * (1 - a) = (p - a) * (1 - p - a) := by ring
      have := mul_nonneg (sub_nonneg.mpr hp.1) h
      linarith
    · have e : p * (1 - p) - b * (1 - b) = (b - p) * (p + b - 1) := by ring
      have := mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ p + b - 1 by linarith [hp.2])
      linarith
  have hsq : s ≤ √(p * (1 - p)) := Real.le_sqrt_of_sq_le hpq
  have hD : 0 < 2 * √(σ ^ 2) * (1 - p) * √(p * (1 - p)) := by
    have := Real.sqrt_pos.mpr (mul_pos hp0 hq)
    have := Real.sqrt_pos.mpr (pow_pos hσ 2)
    positivity
  rw [limitRatio, div_le_iff₀ hD, Real.sqrt_sq hσ.le]
  have h3 : M * (2 * σ * (1 - b) * s) ≤ M * (2 * σ * (1 - p) * √(p * (1 - p))) := by
    apply mul_le_mul_of_nonneg_left _ hM0
    have := sub_pos.mpr hb
    gcongr
  unfold limitNumerator
  linarith

theorem intervalIntegrable_limit_arcsin (ρ a b : ℝ) :
    IntervalIntegrable (fun p ↦ arcsin (min 1 (limitRatio ρ p))) volume a b :=
  intervalIntegrable_arcsin_comp (u := fun p ↦ min 1 (limitRatio ρ p))
    (measurable_const.min (measurable_limitRatio ρ)) a b

/-- Splitting the clipped threshold integral at an intermediate latitude. -/
theorem integral_limit_arcsin_split {ρ a b c B₁ B₂ : ℝ}
    (h₁ : ∫ p in a..b, arcsin (min 1 (limitRatio ρ p)) ≤ π * B₁)
    (h₂ : ∫ p in b..c, arcsin (min 1 (limitRatio ρ p)) ≤ π * B₂) :
    ∫ p in a..c, arcsin (min 1 (limitRatio ρ p)) ≤ π * (B₁ + B₂) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_limit_arcsin ρ a b)
    (intervalIntegrable_limit_arcsin ρ b c)]
  linarith

/-- On any latitude interval the clipped arcsine is at most `π / 2`. -/
theorem integral_limit_arcsin_le_half {ρ a b : ℝ} (hab : a ≤ b) :
    ∫ p in a..b, arcsin (min 1 (limitRatio ρ p)) ≤ π * ((b - a) * (1 / 2)) := by
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_limit_arcsin ρ a b)
    intervalIntegrable_const (fun p _ ↦ arcsin_le_pi_div_two (min 1 (limitRatio ρ p)))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- `log (1 + (5/12)²) = 2 log (13/12)` is at least `4/25 + 4/46875`. -/
theorem log_one_add_sq_five_twelfths : (4 : ℝ) / 25 + 4 / 46875 ≤ log (1 + (5 / 12) ^ 2) := by
  have e : (1 : ℝ) + (5 / 12) ^ 2 = (1 + 12⁻¹) ^ 2 := by norm_num
  have hs := Real.hasSum_log_one_add_inv (show (0 : ℝ) < 12 by norm_num)
  have h := sum_le_hasSum (Finset.range 2) (fun k _ ↦ by positivity) hs
  norm_num [Finset.sum_range_succ] at h
  rw [e, Real.log_pow]
  push_cast
  linarith

/-- **One latitude interval of the rational bound** at `ρ = (5/12)²`. -/
theorem integral_limit_arcsin_piece {a b u0 S0 s M Ag c : ℝ} (K : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hu : u0 = 0 ∨ (0 ≤ u0 ∧ u0 ≤ 2 * a - 1) ∨ (0 ≤ u0 ∧ u0 ≤ 1 - 2 * b))
    (hS0 : 0 ≤ S0) (hS : S0 ≤ entropySeries K u0)
    (hAa : a ^ 2 + (1 - a) ^ 2 + (5 / 12) ^ 2 * a ≤ Ag)
    (hAb : b ^ 2 + (1 - b) ^ 2 + (5 / 12) ^ 2 * b ≤ Ag)
    (hs0 : 0 ≤ s) (hsa : s ^ 2 ≤ a * (1 - a)) (hsb : s ^ 2 ≤ b * (1 - b))
    (hM : Ag - (1 + a * (4 / 25 + 4 / 46875) + (a * (4 / 25 + 4 / 46875)) ^ 2 / 2) *
        ((1 + S0 + S0 ^ 2 / 2 + S0 ^ 3 / 6) / 2) ≤ M * (2 * (5 / 12) * (1 - b) * s))
    (hM0 : 0 ≤ M) (hc : (M ≤ 1 ∧ M / 3 ≤ c ∧ 2 * M / 3 - 1 / 6 ≤ c) ∨ 1 / 2 ≤ c) :
    ∫ p in a..b, arcsin (min 1 (limitRatio ((5 / 12) ^ 2) p)) ≤ π * ((b - a) * c) := by
  have hm (p : ℝ) (hp : p ∈ Icc a b) : limitRatio ((5 / 12) ^ 2) p ≤ M :=
    limitRatio_le_piece K (by norm_num) (by norm_num) log_one_add_sq_five_twelfths ha hab hb hu
      hS0 hS hAa hAb hs0 hsa hsb hM hM0 hp
  have h := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_limit_arcsin ((5 / 12) ^ 2) a b) intervalIntegrable_const
    (fun p hp ↦ arcsin_min_le (limitRatio_nonneg ⟨ha.le.trans hp.1, hp.2.trans hb.le⟩
      (sq_nonneg _)) (hm p hp) hc)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- A bound on the clipped threshold integral bounds the limiting good fraction. -/
theorem limitFraction_le_of_integral {ρ C : ℝ}
    (h : ∫ p in (0 : ℝ)..1, arcsin (min 1 (limitRatio ρ p)) ≤ π * C) :
    limitFraction ρ ≤ 1 / 2 + C := by
  unfold limitFraction
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr pi_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ pi_ne_zero, one_mul] at this
  linarith

end PetzPinching
