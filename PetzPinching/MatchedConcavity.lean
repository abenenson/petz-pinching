import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concavity of the matched slack difference in the antipodal phase

For the qubit Petz-pinching problem, the difference between the slack of a reference and the slack of its
matched limit law, as a function of `t = -cos θ ∈ [0, 1]` at a fixed latitude, has the form
`log X(t) - log Y(t) + (c₀ + c₁ t)` with affine `X(t) = X₀ - X₁ t` (recovered overlap) and
`Y(t) = Y₀ - Y₁ t` (limiting overlap). This file proves:

* `PetzPinching.concaveOn_log_sub_log_affine`: such a function is concave on any convex set where `X, Y > 0`,
  as soon as `0 ≤ Y₁` and `Y₁ X₀ ≤ X₁ Y₀`.
* `PetzPinching.matched_cross`: the cross condition `Y₁ X₀ ≤ X₁ Y₀` for the concrete coefficients of the
  matched comparison, for `0 < p < 1`, `0 ≤ α`, `0 ≤ σ`, `α σ ≤ 1`.
* `PetzPinching.min_endpoints_le`: hence the difference is at least the smaller of its values at `t = 0` and
  `t = 1`, so the comparison on `[0, 1]` reduces to the two endpoints.
* `PetzPinching.bprime`: the `t = 0` endpoint inequality (the recovered overlap and `log(1+α²)` part of the matched boundary estimate).
* `PetzPinching.limit_numerator_nonneg`, `PetzPinching.limit_numerator_mono`: the numerator
  `N = p² + q² + ρ p - (1+ρ)^p p^p q^q` of the limit-law threshold is `≥ 0` and nondecreasing in `ρ`
  (used to bound the limiting fraction).
-/

open Set Real

namespace PetzPinching

/-- A function `log X(t) - log Y(t) + (c₀ + c₁ t)` with affine `X, Y` is concave on a convex set where both
are positive, provided `0 ≤ Y₁` and `Y₁ X₀ ≤ X₁ Y₀`. -/
theorem concaveOn_log_sub_log_affine {D : Set ℝ} (hD : Convex ℝ D)
    {X₀ X₁ Y₀ Y₁ c₀ c₁ : ℝ} (hX : ∀ t ∈ D, 0 < X₀ - X₁ * t) (hY : ∀ t ∈ D, 0 < Y₀ - Y₁ * t)
    (hY₁ : 0 ≤ Y₁) (hcross : Y₁ * X₀ ≤ X₁ * Y₀) :
    ConcaveOn ℝ D
      (fun t => Real.log (X₀ - X₁ * t) - Real.log (Y₀ - Y₁ * t) + (c₀ + c₁ * t)) := by
  set f : ℝ → ℝ := fun t => Real.log (X₀ - X₁ * t) - Real.log (Y₀ - Y₁ * t) + (c₀ + c₁ * t) with hf_def
  -- the derivative on `D`
  have hder : ∀ t ∈ D, HasDerivAt f
      (-X₁ / (X₀ - X₁ * t) - -Y₁ / (Y₀ - Y₁ * t) + c₁) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => X₀ - X₁ * t) (-X₁) t := by
      simpa using ((hasDerivAt_id t).const_mul X₁).const_sub X₀
    have h2 : HasDerivAt (fun t => Y₀ - Y₁ * t) (-Y₁) t := by
      simpa using ((hasDerivAt_id t).const_mul Y₁).const_sub Y₀
    have h3 : HasDerivAt (fun t => c₀ + c₁ * t) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    exact ((h1.log (hX t ht).ne').sub (h2.log (hY t ht).ne')).add h3
  have hcont : ContinuousOn f D := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior D) :=
    fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
  -- key pointwise facts: `0 ≤ Y₁/Y(τ) ≤ X₁/X(τ)`
  have hratio : ∀ τ ∈ D, Y₁ / (Y₀ - Y₁ * τ) ≤ X₁ / (X₀ - X₁ * τ) := by
    intro τ hτ
    have hXτ := hX τ hτ
    have hYτ := hY τ hτ
    rw [div_le_div_iff₀ hYτ hXτ]
    nlinarith
  have hnonneg : ∀ τ ∈ D, 0 ≤ Y₁ / (Y₀ - Y₁ * τ) := fun τ hτ => div_nonneg hY₁ (hY τ hτ).le
  refine AntitoneOn.concaveOn_of_deriv hD hcont hdiff ?_
  intro s hs t ht hst
  have hsD := interior_subset hs
  have htD := interior_subset ht
  rw [(hder s hsD).deriv, (hder t htD).deriv]
  -- write the derivative via the ratios a = X₁/X, b = Y₁/Y
  have hXs := hX s hsD
  have hXt := hX t htD
  have hYs := hY s hsD
  have hYt := hY t htD
  have eX : X₁ / (X₀ - X₁ * t) - X₁ / (X₀ - X₁ * s)
      = (t - s) * (X₁ / (X₀ - X₁ * s)) * (X₁ / (X₀ - X₁ * t)) := by
    field_simp
    ring
  have eY : Y₁ / (Y₀ - Y₁ * t) - Y₁ / (Y₀ - Y₁ * s)
      = (t - s) * (Y₁ / (Y₀ - Y₁ * s)) * (Y₁ / (Y₀ - Y₁ * t)) := by
    field_simp
    ring
  have hprod : (Y₁ / (Y₀ - Y₁ * s)) * (Y₁ / (Y₀ - Y₁ * t))
      ≤ (X₁ / (X₀ - X₁ * s)) * (X₁ / (X₀ - X₁ * t)) :=
    mul_le_mul (hratio s hsD) (hratio t htD) (hnonneg t htD) ((hnonneg s hsD).trans (hratio s hsD))
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have key : (t - s) * ((Y₁ / (Y₀ - Y₁ * s)) * (Y₁ / (Y₀ - Y₁ * t)))
      ≤ (t - s) * ((X₁ / (X₀ - X₁ * s)) * (X₁ / (X₀ - X₁ * t))) :=
    mul_le_mul_of_nonneg_left hprod hts
  have e1 : -X₁ / (X₀ - X₁ * t) = -(X₁ / (X₀ - X₁ * t)) := neg_div _ _
  have e2 : -X₁ / (X₀ - X₁ * s) = -(X₁ / (X₀ - X₁ * s)) := neg_div _ _
  have e3 : -Y₁ / (Y₀ - Y₁ * t) = -(Y₁ / (Y₀ - Y₁ * t)) := neg_div _ _
  have e4 : -Y₁ / (Y₀ - Y₁ * s) = -(Y₁ / (Y₀ - Y₁ * s)) := neg_div _ _
  rw [e1, e2, e3, e4]
  nlinarith [eX, eY, key]

/-- The cross condition for the matched comparison. With `X(t) = pA(t) + Q(t)` and `Y(t) = p² + Q(t)`,
`pA(t) = p (p + α² q - 2 α r t)/(1+α²)`, `Q(t) = q (σ² p + q - 2 σ r t)/(1+σ²)`, `r = √(pq)`, the slopes are
`X₁ = 2 r (p α/(1+α²) + q σ/(1+σ²))`, `Y₁ = 2 r q σ/(1+σ²)`, and `Y₁ X₀ ≤ X₁ Y₀`. -/
theorem matched_cross {p α σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 ≤ α) (hσ : 0 ≤ σ)
    (hασ : α * σ ≤ 1) :
    let q := 1 - p
    let r := Real.sqrt (p * q)
    let X₀ := p * (p + α ^ 2 * q) / (1 + α ^ 2) + q * (σ ^ 2 * p + q) / (1 + σ ^ 2)
    let Y₀ := p ^ 2 + q * (σ ^ 2 * p + q) / (1 + σ ^ 2)
    let X₁ := 2 * r * (p * α / (1 + α ^ 2) + q * σ / (1 + σ ^ 2))
    let Y₁ := 2 * r * (q * σ / (1 + σ ^ 2))
    Y₁ * X₀ ≤ X₁ * Y₀ := by
  intro q r X₀ Y₀ X₁ Y₁
  have hq : 0 < q := by simp only [q]; linarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hA : 0 < 1 + α ^ 2 := by positivity
  have hS : 0 < 1 + σ ^ 2 := by positivity
  -- X₁ Y₀ - Y₁ X₀ = (p α/(1+α²)) · 2 r · [p² + q (σ² p + q - α σ (q - p))/(1+σ²)]
  have hid : X₁ * Y₀ - Y₁ * X₀ = (p * α / (1 + α ^ 2)) * (2 * r) *
      (p ^ 2 + q * (σ ^ 2 * p + q - α * σ * (q - p)) / (1 + σ ^ 2)) := by
    simp only [X₀, Y₀, X₁, Y₁]
    field_simp
    ring
  have hbr : 0 ≤ p ^ 2 + q * (σ ^ 2 * p + q - α * σ * (q - p)) / (1 + σ ^ 2) := by
    have h1 : 0 ≤ σ ^ 2 * p + q - α * σ * (q - p) := by
      rcases le_total p q with hpq | hpq
      · -- q - p ≥ 0 and α σ ≤ 1
        have : α * σ * (q - p) ≤ q - p := by
          have := mul_le_mul_of_nonneg_right hασ (sub_nonneg.mpr hpq)
          simpa using this
        nlinarith [sq_nonneg σ]
      · have : α * σ * (q - p) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hσ) (sub_nonpos.mpr hpq)
        nlinarith [sq_nonneg σ]
    positivity
  have hpos : 0 ≤ (p * α / (1 + α ^ 2)) * (2 * r) *
      (p ^ 2 + q * (σ ^ 2 * p + q - α * σ * (q - p)) / (1 + σ ^ 2)) := by
    have : 0 ≤ p * α / (1 + α ^ 2) := div_nonneg (mul_nonneg hp0.le hα) hA.le
    positivity
  linarith [hid, hpos]

/-- A concave function on `[0, 1]` is at least the smaller of its endpoint values. -/
theorem min_endpoints_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (f 0) (f 1) ≤ f t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hseg : t ∈ segment ℝ (0 : ℝ) 1 := by
    rw [segment_eq_Icc zero_le_one]
    exact ht
  exact hf.ge_on_segment h0 h1 hseg

/-- The reduction: if `X, Y > 0` on `[0, 1]`, `0 ≤ Y₁` and the cross condition holds, then
`log X(t) - log Y(t) + (c₀ + c₁ t)` on `[0, 1]` is at least its minimum over the two endpoints. -/
theorem reduction_to_endpoints {X₀ X₁ Y₀ Y₁ c₀ c₁ : ℝ}
    (hX : ∀ t ∈ Icc (0 : ℝ) 1, 0 < X₀ - X₁ * t) (hY : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Y₀ - Y₁ * t)
    (hY₁ : 0 ≤ Y₁) (hcross : Y₁ * X₀ ≤ X₁ * Y₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (Real.log X₀ - Real.log Y₀ + c₀)
        (Real.log (X₀ - X₁) - Real.log (Y₀ - Y₁) + (c₀ + c₁))
      ≤ Real.log (X₀ - X₁ * t) - Real.log (Y₀ - Y₁ * t) + (c₀ + c₁ * t) := by
  have hc := concaveOn_log_sub_log_affine (convex_Icc (0 : ℝ) 1) hX hY hY₁ hcross (c₀ := c₀) (c₁ := c₁)
  have := min_endpoints_le hc ht
  simpa using this

/-- The `t = 0` endpoint (matched boundary estimate): with `pA₀ = p (p + α² q)/(1+α²)` and any `Q ≥ 0`,
`log((pA₀ + Q)/(p² + Q)) + p log(1+α²) ≥ 0`. Proof: Bernoulli `(1+α²)^q ≤ 1 + q α²` reduces it to
`α² p (q² + Q) ≥ 0`. -/
theorem bprime {p α Q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : 0 ≤ Q) (hpos : 0 < p ^ 2 + Q) :
    0 ≤ Real.log ((p * (p + α ^ 2 * (1 - p)) / (1 + α ^ 2) + Q) / (p ^ 2 + Q))
        + p * Real.log (1 + α ^ 2) := by
  set q := 1 - p with hq_def
  have hq0 : 0 ≤ q := by simp only [q]; linarith
  have hq1 : q ≤ 1 := by simp only [q]; linarith
  set A := 1 + α ^ 2 with hA_def
  have hA : 0 < A := by positivity
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  -- the numerator is positive
  have hnum : 0 < p * (p + α ^ 2 * q) / A + Q := by
    rcases eq_or_lt_of_le hp0 with h | h
    · subst h; simpa using hpos
    · have : 0 < p * (p + α ^ 2 * q) / A := by
        apply div_pos _ hA
        exact mul_pos h (by nlinarith)
      linarith
  -- Bernoulli: A^q ≤ 1 + q α²
  have hbern : A ^ q ≤ 1 + q * α ^ 2 :=
    rpow_one_add_le_one_add_mul_self (by linarith) hq0 hq1
  have hAq : 0 < A ^ q := Real.rpow_pos_of_pos hA q
  -- A^p = A / A^q
  have hAp : A ^ p = A / A ^ q := by
    have : p = 1 - q := by simp only [q]; ring
    rw [this, Real.rpow_sub hA, Real.rpow_one]
  -- main inequality: (p² + Q) ≤ num * A^p
  have hmain : p ^ 2 + Q ≤ (p * (p + α ^ 2 * q) / A + Q) * A ^ p := by
    rw [hAp]
    have h1 : (p * (p + α ^ 2 * q) / A + Q) * (A / A ^ q)
        = (p * (p + α ^ 2 * q) + Q * A) / A ^ q := by
      field_simp
    rw [h1, le_div_iff₀ hAq]
    have h2 : (p ^ 2 + Q) * A ^ q ≤ (p ^ 2 + Q) * (1 + q * α ^ 2) :=
      mul_le_mul_of_nonneg_left hbern hpos.le
    have h3 : (p ^ 2 + Q) * (1 + q * α ^ 2) ≤ p * (p + α ^ 2 * q) + Q * A := by
      have hpq : p + q = 1 := by simp only [q]; ring
      have : p * (p + α ^ 2 * q) + Q * A - (p ^ 2 + Q) * (1 + q * α ^ 2)
          = α ^ 2 * p * (q ^ 2 + Q) := by
        simp only [A]
        have hp' : p = 1 - q := by linarith
        rw [hp']
        ring
      have : 0 ≤ α ^ 2 * p * (q ^ 2 + Q) := by positivity
      linarith
    linarith
  have hlogA : p * Real.log A = Real.log (A ^ p) := (Real.log_rpow hA p).symm
  rw [hlogA, ← Real.log_mul (div_pos hnum hpos).ne' (Real.rpow_pos_of_pos hA p).ne']
  apply Real.log_nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  exact hmain

/-- Numerator of the limit-law threshold is nonnegative:
`(1+ρ)^p · p^p (1-p)^(1-p) ≤ p² + (1-p)² + ρ p` (Bernoulli and weighted AM-GM). -/
theorem limit_numerator_nonneg {p ρ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) :
    (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p)) ≤ p ^ 2 + (1 - p) ^ 2 + ρ * p := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hG : p ^ p * (1 - p) ^ (1 - p) ≤ p * p + (1 - p) * (1 - p) :=
    Real.geom_mean_le_arith_mean2_weighted hp0 hq0 hp0 hq0 (by ring)
  have hG0 : 0 ≤ p ^ p * (1 - p) ^ (1 - p) :=
    mul_nonneg (Real.rpow_nonneg hp0 _) (Real.rpow_nonneg hq0 _)
  have hB : (1 + ρ) ^ p ≤ 1 + p * ρ := rpow_one_add_le_one_add_mul_self (by linarith) hp0 hp1
  have hB0 : 0 ≤ 1 + p * ρ := by positivity
  have h1 : (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p)) ≤ (1 + p * ρ) * (p * p + (1 - p) * (1 - p)) :=
    mul_le_mul hB hG hG0 hB0
  have h2 : (1 + p * ρ) * (p * p + (1 - p) * (1 - p)) ≤ p ^ 2 + (1 - p) ^ 2 + ρ * p := by
    have hpq : p * p + (1 - p) * (1 - p) ≤ 1 := by nlinarith
    have hpρ : 0 ≤ p * ρ := mul_nonneg hp0 hρ
    nlinarith
  linarith

/-- The numerator of the limit-law threshold is nondecreasing in `ρ`. -/
theorem limit_numerator_mono {p ρ ρ' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') :
    p ^ 2 + (1 - p) ^ 2 + ρ * p - (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p))
      ≤ p ^ 2 + (1 - p) ^ 2 + ρ' * p - (1 + ρ') ^ p * (p ^ p * (1 - p) ^ (1 - p)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  set latitudeSlack := p ^ p * (1 - p) ^ (1 - p) with hG_def
  have hG0 : 0 ≤ latitudeSlack := mul_nonneg (Real.rpow_nonneg hp0 _) (Real.rpow_nonneg hq0 _)
  have hG1 : latitudeSlack ≤ 1 := by
    have hG : latitudeSlack ≤ p * p + (1 - p) * (1 - p) :=
      Real.geom_mean_le_arith_mean2_weighted hp0 hq0 hp0 hq0 (by ring)
    nlinarith
  have hb : 0 < 1 + ρ := by linarith
  set d := (ρ' - ρ) / (1 + ρ) with hd_def
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hb.le
  -- (1+ρ')^p = (1+ρ)^p (1+d)^p ≤ (1+ρ)^p (1 + p d)
  have hsplit : 1 + ρ' = (1 + ρ) * (1 + d) := by
    simp only [d]; field_simp; ring
  have hB : (1 + d) ^ p ≤ 1 + p * d := rpow_one_add_le_one_add_mul_self (by linarith) hp0 hp1
  have hpow : (1 + ρ') ^ p ≤ (1 + ρ) ^ p * (1 + p * d) := by
    rw [hsplit, Real.mul_rpow hb.le (by linarith)]
    exact mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hb.le _)
  have hle : (1 + ρ) ^ p ≤ 1 + ρ := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + ρ by linarith) hp1
    simpa using this
  have hΔ : (1 + ρ') ^ p - (1 + ρ) ^ p ≤ p * (ρ' - ρ) := by
    have h1 : (1 + ρ) ^ p * (p * d) ≤ (1 + ρ) * (p * d) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg hp0 hd0)
    have h2 : (1 + ρ) * (p * d) = p * (ρ' - ρ) := by
      simp only [d]; field_simp
    nlinarith
  have hΔ0 : 0 ≤ (1 + ρ') ^ p - (1 + ρ) ^ p := by
    have := Real.rpow_le_rpow hb.le (show 1 + ρ ≤ 1 + ρ' by linarith) hp0
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hG1 hΔ0]

end PetzPinching
