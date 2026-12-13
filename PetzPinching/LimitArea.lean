import PetzPinching.CapArea
import PetzPinching.MatchedComparison

/-! # The limiting good fraction

For `ρ > 0` and `0 < p < 1` the limiting slack `limitSlack σ p z` with `σ = √ρ` is nonnegative exactly for
phase cosines `z ≥ -min 1 (limitRatio ρ p)`, where

`limitRatio ρ p = (p² + q² + ρ p - (1+ρ)^p p^p q^q) / (2 √ρ q √(p q))`, `q = 1 - p`.

The limiting good fraction is the clipped threshold integral

`limitFraction ρ = 1/2 + π⁻¹ ∫₀¹ arcsin (min 1 (limitRatio ρ p)) dp`.

Main results:

* `limitSlack_nonneg_iff`: the sign of the limiting slack on a latitude is a threshold condition.
* `limitFraction_eq_integral`: the clipped integral is the latitude integral of the good arcs,
  in the same form as `goodFraction_eq_integral`.
* `phaseThreshold_le_limitThreshold`: on a latitude where the antipodal comparison holds, the
  physical threshold is at most the limiting one.
* `limitFraction_le_goodFraction`: if the antipodal comparison holds on every interior latitude,
  the good fraction of the reference is at least `limitFraction (σ²)`.
-/

noncomputable section
open Set Real MeasureTheory
open scoped ComplexOrder
namespace PetzPinching

/-- Numerator `N(ρ, p) = p² + q² + ρ p - (1+ρ)^p p^p q^q` of the limiting cutoff, `q = 1 - p`. -/
def limitNumerator (ρ p : ℝ) : ℝ :=
  p ^ 2 + (1 - p) ^ 2 + ρ * p - (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p))

/-- The limiting cutoff `m_ρ(p) = N(ρ, p) / (2 √ρ q √(p q))` on the phase cosine. -/
def limitRatio (ρ p : ℝ) : ℝ :=
  limitNumerator ρ p / (2 * √ρ * (1 - p) * √(p * (1 - p)))

/-- For `ρ > 0` and `0 < p < 1`, the least phase cosine with nonnegative limiting slack. -/
def limitThreshold (ρ p : ℝ) : ℝ := -min 1 (limitRatio ρ p)

/-- For `ρ > 0`, the limiting good fraction `F_lim(ρ) = 1/2 + π⁻¹ ∫₀¹ arcsin (min 1 m_ρ(p)) dp`.
Totalized division gives `limitFraction 0 = 1/2`. The right-hand limit at zero is one. -/
def limitFraction (ρ : ℝ) : ℝ :=
  1 / 2 + π⁻¹ * ∫ p in (0 : ℝ)..1, arcsin (min 1 (limitRatio ρ p))

/-- The limiting slack written out, with `q = 1 - p` and `r = √(p q)`:
`-(p log p + q log q) + q log (1+σ²) + log (p² + q (σ² p + q + 2 σ r z) / (1+σ²))`. -/
theorem limitSlack_eq (σ p z : ℝ) :
    limitSlack σ p z = -(p * log p + (1 - p) * log (1 - p)) + (1 - p) * log (1 + σ ^ 2) +
      log (p ^ 2 + (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * √(p * (1 - p)) * z) / (1 + σ ^ 2)) :=
  rfl

theorem limitNumerator_nonneg {ρ p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    0 ≤ limitNumerator ρ p := by
  have h := limit_numerator_nonneg hp.1 hp.2 hρ
  unfold limitNumerator
  linarith

theorem limitRatio_nonneg {ρ p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    0 ≤ limitRatio ρ p :=
  div_nonneg (limitNumerator_nonneg hp hρ)
    (by have := sub_nonneg.mpr hp.2; positivity)

theorem limitThreshold_mem {ρ p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    limitThreshold ρ p ∈ Icc (-1 : ℝ) 0 :=
  ⟨neg_le_neg (min_le_left _ _), neg_nonpos.mpr (le_min zero_le_one (limitRatio_nonneg hp hρ))⟩

/-- The rescaled limiting overlap `(1+σ²)(p² + V)` as an affine function of the phase cosine. -/
private def limitOverlap (σ p z : ℝ) : ℝ :=
  p ^ 2 + (1 - p) ^ 2 + σ ^ 2 * p + 2 * σ * (1 - p) * √(p * (1 - p)) * z

/-- The weight `(1+σ²)^p p^p q^q` compared against the rescaled limiting overlap. -/
private def limitWeight (σ p : ℝ) : ℝ := (1 + σ ^ 2) ^ p * (p ^ p * (1 - p) ^ (1 - p))

private theorem limitWeight_pos (σ : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < limitWeight σ p := by
  have hq := sub_pos.mpr hp.2
  unfold limitWeight
  have := hp.1
  positivity

private theorem limitOverlap_pos {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hz : -1 ≤ z) : 0 < limitOverlap σ p z := by
  have hq := sub_pos.mpr hp.2
  have hr : √(p * (1 - p)) = √p * √(1 - p) := Real.sqrt_mul hp.1.le _
  have hsp := Real.sq_sqrt hp.1.le
  have hsq := Real.sq_sqrt hq.le
  have e : limitOverlap σ p (-1) =
      p ^ 2 * (1 + σ ^ 2) + (1 - p) * (σ * √p - √(1 - p)) ^ 2 := by
    unfold limitOverlap
    rw [hr]
    ring_nf
    rw [hsp, hsq]
    ring
  have hmono : limitOverlap σ p (-1) ≤ limitOverlap σ p z := by
    unfold limitOverlap
    have : 0 ≤ 2 * σ * (1 - p) * √(p * (1 - p)) := by positivity
    nlinarith
  have hp0 := hp.1
  have : 0 < limitOverlap σ p (-1) := by rw [e]; positivity
  linarith

/-- The limiting overlap `p² + q (σ² p + q + 2 σ r z) / (1 + σ²)` is positive for `z ≥ -1`. -/
theorem limit_overlap_pos {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) (hz : -1 ≤ z) :
    0 < p ^ 2 + (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * √(p * (1 - p)) * z) / (1 + σ ^ 2) := by
  have h1 : 0 < 1 + σ ^ 2 := by positivity
  have e : p ^ 2 + (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * √(p * (1 - p)) * z) / (1 + σ ^ 2) =
      limitOverlap σ p z / (1 + σ ^ 2) := by
    unfold limitOverlap
    field_simp
    ring
  rw [e]
  exact div_pos (limitOverlap_pos hp hσ hz) h1

/-- The limiting slack is the logarithmic gap between the rescaled overlap and its weight. -/
private theorem limitSlack_eq_log_sub {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hz : -1 ≤ z) :
    limitSlack σ p z = log (limitOverlap σ p z) - log (limitWeight σ p) := by
  have hq := sub_pos.mpr hp.2
  have h1 : 0 < 1 + σ ^ 2 := by positivity
  have e : p ^ 2 + (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * √(p * (1 - p)) * z) / (1 + σ ^ 2) =
      limitOverlap σ p z / (1 + σ ^ 2) := by
    unfold limitOverlap
    field_simp
    ring
  have hw : log (limitWeight σ p) =
      p * log (1 + σ ^ 2) + (p * log p + (1 - p) * log (1 - p)) := by
    unfold limitWeight
    have hp0 := hp.1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow h1, Real.log_rpow hp.1, Real.log_rpow hq]
  rw [limitSlack_eq, e, Real.log_div (limitOverlap_pos hp hσ hz).ne' h1.ne', hw]
  ring

/-- The limiting slack is nonnegative exactly when the threshold numerator dominates the
phase term. -/
private theorem limitSlack_nonneg_iff_numerator {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 ≤ σ) (hz : -1 ≤ z) :
    0 ≤ limitSlack σ p z ↔
      0 ≤ limitNumerator (σ ^ 2) p + 2 * σ * (1 - p) * √(p * (1 - p)) * z := by
  rw [limitSlack_eq_log_sub hp hσ hz, sub_nonneg,
    Real.log_le_log_iff (limitWeight_pos σ hp) (limitOverlap_pos hp hσ hz)]
  unfold limitOverlap limitWeight limitNumerator
  constructor <;> intro h <;> linarith

/-- **Threshold form of the limiting slack.** For `σ > 0` and an interior latitude, the limiting
slack is nonnegative exactly at the phase cosines `z ≥ limitThreshold (σ²) p`. -/
theorem limitSlack_nonneg_iff {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 ≤ limitSlack σ p z ↔ limitThreshold (σ ^ 2) p ≤ z := by
  have hq := sub_pos.mpr hp.2
  have hD : 0 < 2 * σ * (1 - p) * √(p * (1 - p)) := by
    have := Real.sqrt_pos.mpr (mul_pos hp.1 hq)
    positivity
  have hm : limitRatio (σ ^ 2) p =
      limitNumerator (σ ^ 2) p / (2 * σ * (1 - p) * √(p * (1 - p))) := by
    rw [limitRatio, Real.sqrt_sq hσ.le]
  rw [limitSlack_nonneg_iff_numerator hp hσ.le hz.1, limitThreshold, ← max_neg_neg, max_le_iff, hm]
  constructor
  · intro h
    refine ⟨hz.1, ?_⟩
    rw [neg_le, le_div_iff₀ hD]
    nlinarith
  · rintro ⟨-, h⟩
    rw [neg_le, le_div_iff₀ hD] at h
    nlinarith

/-- The limiting slack is nonnegative at its threshold, including the degenerate case `σ = 0`. -/
theorem limitSlack_limitThreshold_nonneg {σ p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ) :
    0 ≤ limitSlack σ p (limitThreshold (σ ^ 2) p) := by
  have hp' := Ioo_subset_Icc_self hp
  have ht := limitThreshold_mem hp' (sq_nonneg σ)
  rw [limitSlack_nonneg_iff_numerator hp hσ ht.1, limitThreshold]
  have hN := limitNumerator_nonneg hp' (sq_nonneg σ)
  rcases hσ.eq_or_lt with rfl | hσ
  · simp only [mul_zero, zero_mul, add_zero]
    simpa using hN
  have hq := sub_pos.mpr hp.2
  have hD : 0 < 2 * σ * (1 - p) * √(p * (1 - p)) := by
    have := Real.sqrt_pos.mpr (mul_pos hp.1 hq)
    positivity
  have hm : limitRatio (σ ^ 2) p * (2 * σ * (1 - p) * √(p * (1 - p))) =
      limitNumerator (σ ^ 2) p := by
    rw [limitRatio, Real.sqrt_sq hσ.le, div_mul_cancel₀ _ hD.ne']
  have := mul_le_mul_of_nonneg_right (min_le_right 1 (limitRatio (σ ^ 2) p)) hD.le
  nlinarith

/-- Above its threshold the limiting slack is strictly positive. -/
theorem limitSlack_pos {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hz : -1 ≤ z)
    (h : limitThreshold (σ ^ 2) p < z) : 0 < limitSlack σ p z := by
  have hp' := Ioo_subset_Icc_self hp
  have ht := limitThreshold_mem hp' (sq_nonneg σ)
  have h0 := limitSlack_limitThreshold_nonneg hp hσ.le
  rw [limitSlack_nonneg_iff_numerator hp hσ.le ht.1] at h0
  have hq := sub_pos.mpr hp.2
  have hD : 0 < 2 * σ * (1 - p) * √(p * (1 - p)) := by
    have := Real.sqrt_pos.mpr (mul_pos hp.1 hq)
    positivity
  rw [limitSlack_eq_log_sub hp hσ.le hz, sub_pos,
    Real.log_lt_log_iff (limitWeight_pos σ hp) (limitOverlap_pos hp hσ.le hz)]
  unfold limitOverlap limitWeight
  unfold limitNumerator at h0
  nlinarith

/-- Below its threshold the limiting slack is strictly negative. -/
theorem limitSlack_neg {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hz : -1 ≤ z)
    (h : z < limitThreshold (σ ^ 2) p) : limitSlack σ p z < 0 := by
  have ht := limitThreshold_mem (Ioo_subset_Icc_self hp) (sq_nonneg σ)
  by_contra h'
  exact (not_le.mpr h) ((limitSlack_nonneg_iff hp hσ ⟨hz, by linarith [ht.2]⟩).mp (not_lt.mp h'))

theorem measurable_limitRatio (ρ : ℝ) : Measurable (limitRatio ρ) := by
  unfold limitRatio limitNumerator
  fun_prop

/-- The clipped threshold integral is the latitude integral of the normalized good arcs of the
limiting slack, in the form of `goodFraction_eq_integral`. -/
theorem limitFraction_eq_integral (ρ : ℝ) :
    limitFraction ρ = ∫ p in (0 : ℝ)..1, arccos (limitThreshold ρ p) / π := by
  have e (p : ℝ) :
      arccos (limitThreshold ρ p) / π = 1 / 2 + arcsin (min 1 (limitRatio ρ p)) / π := by
    rw [limitThreshold, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp
    ring
  simp only [e]
  have hi := intervalIntegrable_arcsin_comp (u := fun p ↦ min 1 (limitRatio ρ p))
    (measurable_const.min (measurable_limitRatio ρ)) 0 1
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const π),
    intervalIntegral.integral_const, limitFraction, intervalIntegral.integral_div]
  simp only [sub_zero, smul_eq_mul, one_mul]
  ring

theorem intervalIntegrable_limit_arc (ρ : ℝ) :
    IntervalIntegrable (fun p ↦ arccos (limitThreshold ρ p) / π) volume 0 1 := by
  have hm : Measurable (limitThreshold ρ) :=
    (measurable_const.min (measurable_limitRatio ρ)).neg
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp)
    ((Real.continuous_arccos.measurable.comp hm).div_const π).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, abs_of_nonneg (arccos_nonneg _)]
  exact div_le_one_of_le₀ (arccos_le_pi _) Real.pi_pos.le

/-- **The endpoint comparison for one reference `B`.** At `z = -1` on each interior latitude,
the physical slack dominates the matched limiting slack. In the real nonnegative gauge, Lean
derives the comparison on `[-1, 0]` and the resulting area bound from this endpoint. -/
def AntipodalComparison (B : QubitState) : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) 1, limitSlack (matchedSigma B) p (-1) ≤ latitudeSlack B p (-1)

theorem matchedSigma_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) :
    0 ≤ matchedSigma B :=
  div_nonneg (Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)).1
    (Complex.pos_iff.mp ((HermitianMat.sqrt_posDef hB).diag_pos (i := 1))).1.le

/-- Only the antipodal comparison remains to certify the entire unfavorable half-latitude. -/
private theorem limitSlack_le_latitudeSlack_of_antipodal (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : limitSlack (matchedSigma B) p (-1) ≤ latitudeSlack B p (-1)) :
    limitSlack (matchedSigma B) p (-t) ≤ latitudeSlack B p (-t) := by
  exact sub_nonneg.mp ((le_min (sub_nonneg.mpr (limitSlack_zero_le_latitudeSlack B hB hp))
    (sub_nonneg.mpr h)).trans (matchedDifference_min_endpoints B hB hg hp ht))

/-- On a latitude where the antipodal comparison holds, the physical phase threshold is at most
the limiting threshold. -/
theorem phaseThreshold_le_limitThreshold (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : limitSlack (matchedSigma B) p (-1) ≤ latitudeSlack B p (-1)) :
    phaseThreshold B p ≤ limitThreshold (matchedSigma B ^ 2) p := by
  have hσ := matchedSigma_nonneg B hB hg
  have ht := limitThreshold_mem (Ioo_subset_Icc_self hp) (sq_nonneg (matchedSigma B))
  have hG := limitSlack_le_latitudeSlack_of_antipodal B hB hg hp
    (t := -limitThreshold (matchedSigma B ^ 2) p) ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
  rw [neg_neg] at hG
  exact csInf_le ⟨-1, fun _ hz ↦ hz.1.1⟩
    ⟨⟨ht.1, ht.2.trans zero_le_one⟩, (limitSlack_limitThreshold_nonneg hp hσ).trans hG⟩

/-- **Area step.** If the antipodal comparison holds on every interior latitude of the real
gauge, the good fraction is at least the integral `limitFraction (σ²)`, where `σ` is the
matched ratio `S₀₁ / S₁₁` of the square root in that gauge. -/
theorem limitFraction_le_goodFraction (B : QubitState) (hB : B.m.PosDef)
    (h : AntipodalComparison (realGauge B)) :
    limitFraction (matchedSigma (realGauge B) ^ 2) ≤ goodFraction B hB := by
  have hC := realGauge_pos B hB
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  rw [limitFraction_eq_integral, goodFraction_eq_integral]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (intervalIntegrable_limit_arc _)
    (intervalIntegrable_good_arc B hB) fun p hp ↦ ?_
  exact div_le_div_of_nonneg_right
    (Real.arccos_le_arccos (phaseThreshold_le_limitThreshold _ hC hg hp (h p hp))) Real.pi_pos.le

/-- Bloch vectors at which the limiting slack with coupling `σ` is nonnegative. The slack is
evaluated at the population `(1 + n₂) / 2` and the phase cosine `n₀ / √(1 - n₂²)` of the vector. -/
def limitRegion (σ : ℝ) : Set BlochSphere :=
  {n | 0 ≤ limitSlack σ ((1 + n.val 2) / 2) (n.val 0 / √(1 - n.val 2 ^ 2))}

theorem limitRegion_measurable (σ : ℝ) : MeasurableSet (limitRegion σ) := by
  apply measurableSet_le measurable_const
  simp only [limitSlack_eq]
  fun_prop

/-- Length of the arc of azimuths in a centered period whose cosine is at least `t`. -/
private theorem arc_length {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    volume.real {θ ∈ Ioc (-π) π | t ≤ cos θ} = 2 * arccos t := by
  have hc : cos (arccos t) = t := cos_arccos ht.1 ht.2
  have e : {θ ∈ Icc (-π) π | t ≤ cos θ} = Icc (-arccos t) (arccos t) := by
    ext θ
    simp only [mem_ofPred_eq, mem_Icc]
    rw [← abs_le, ← abs_le]
    constructor
    · rintro ⟨hθ, h⟩
      apply (strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg t, arccos_le_pi t⟩ ⟨abs_nonneg θ, hθ⟩).mp
      rwa [hc, cos_abs]
    · intro h
      refine ⟨h.trans (arccos_le_pi t), ?_⟩
      rw [← hc, ← cos_abs θ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) h
  have hae : volume.real {θ ∈ Ioc (-π) π | t ≤ cos θ} =
      volume.real {θ ∈ Icc (-π) π | t ≤ cos θ} := by
    apply measureReal_congr
    exact (Ioc_ae_eq_Icc (μ := volume)).inter Filter.EventuallyEq.rfl
  rw [hae, e, volume_real_Icc_of_le (by linarith [arccos_nonneg t])]
  ring

private theorem limit_section {σ p : ℝ} (hσ : 0 < σ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    volume.real (Prod.mk p ⁻¹' chartRegion (limitRegion σ)) =
      2 * arccos (limitThreshold (σ ^ 2) p) := by
  have hp' := Ioo_subset_Icc_self hp
  have hw : 0 < √(1 - (2 * p - 1) ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]
  have e : Prod.mk p ⁻¹' chartRegion (limitRegion σ) =
      {θ ∈ Ioc (-π) π | limitThreshold (σ ^ 2) p ≤ cos θ} := by
    ext θ
    change ((p ∈ Ioo 0 1 ∧ θ ∈ Ioc (-π) π) ∧
      latitudeVector p θ ∈ Subtype.val '' limitRegion σ) ↔ _
    rw [← blochPoint_azimuthKet hp', Subtype.val_injective.mem_set_image]
    simp only [limitRegion, mem_ofPred_eq]
    rw [blochPoint_azimuthKet hp']
    have h0 : latitudeVector p θ 0 = √(1 - (2 * p - 1) ^ 2) * cos θ := rfl
    have h2 : latitudeVector p θ 2 = 2 * p - 1 := rfl
    rw [h0, h2, mul_div_cancel_left₀ _ hw.ne', show (1 + (2 * p - 1)) / 2 = p by ring,
      limitSlack_nonneg_iff hp hσ ⟨neg_one_le_cos θ, cos_le_one θ⟩]
    simp [hp]
  rw [e, arc_length (Icc_subset_Icc_right zero_le_one
    (limitThreshold_mem hp' (sq_nonneg σ)))]

/-- **Area at positive coupling.** For `ρ = σ²` with `σ > 0`, `limitFraction ρ` equals the
normalized area of the Bloch vectors with nonnegative limiting slack. At `ρ = 0`, Lean’s
division convention gives `limitFraction 0 = 1/2`, while the limiting good set has full area. -/
theorem limitFraction_eq_area {σ : ℝ} (hσ : 0 < σ) :
    limitFraction (σ ^ 2) =
      (volume : Measure BlochSpace).toSphere.real (limitRegion σ) /
        (volume : Measure BlochSpace).toSphere.real univ := by
  rw [area_eq_latitude_integral (limitRegion_measurable σ), sphere_area,
    setIntegral_congr_fun measurableSet_Ioo (fun p hp ↦ limit_section hσ hp),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, limitFraction_eq_integral, intervalIntegral.integral_div]
  field_simp
  ring

end PetzPinching
