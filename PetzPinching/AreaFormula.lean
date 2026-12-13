import PetzPinching.Latitude
import PetzPinching.SphericalChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Exact normalized good area for an arbitrary faithful reference -/

noncomputable section
open MeasureTheory Set Real
open scoped ComplexOrder
namespace PetzPinching

private theorem arc_shift (t a : ℝ) :
    volume.real {θ ∈ Ioc (-π) π | t ≤ cos (θ+a)} =
      volume.real {θ ∈ Icc (-π) π | t ≤ cos θ} := by
  classical
  let f (θ : ℝ) : ℝ := if t ≤ cos θ then 1 else 0
  have hper : Function.Periodic f (2*π) := fun θ ↦ by simp [f, cos_add_two_pi]
  have integ (d : ℝ) : ∫ θ in (-π)..π, f (θ+d) =
      volume.real {θ ∈ Ioc (-π) π | t ≤ cos (θ+d)} := by
    rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
    change ∫ θ in _, ({u : ℝ | t ≤ cos (u+d)}.indicator (fun _ ↦ (1 : ℝ))) θ = _
    rw [setIntegral_indicator (measurableSet_le measurable_const (by fun_prop)), setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    rfl
  rw [← integ, intervalIntegral.integral_comp_add_right]
  have e := hper.intervalIntegral_add_eq (-π+a) (-π)
  rw [show -π+a+2*π = π+a by ring, show -π+2*π = π by ring] at e
  rw [e, show (∫ θ in (-π)..π, f θ) = volume.real {θ ∈ Ioc (-π) π | t ≤ cos θ} by
    simpa only [add_zero] using integ 0]
  apply measureReal_congr
  exact (Ioc_ae_eq_Icc (μ := volume)).inter Filter.EventuallyEq.rfl

private theorem section_length (B : QubitState) (hB : B.m.PosDef) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    volume.real (Prod.mk p ⁻¹' chartRegion (goodRegion B hB)) =
      2 * arccos (phaseThreshold (realGauge B) p) := by
  let C := realGauge B
  let t := phaseThreshold C p
  let a := (B.m 0 1).arg
  have hg : 0 ≤ C.m 0 1 := by change 0 ≤ (realGauge B).m 0 1; rw [realGauge_entry]; positivity
  have hp' := Ioo_subset_Icc_self hp
  have iff_cos (θ : ℝ) : 0 ≤ latitudeSlack C p (cos θ) ↔ t ≤ cos θ := by
    have h := Set.ext_iff.mp (good_cosines C (realGauge_pos B hB) hg hp') (cos θ)
    simpa [Real.neg_one_le_cos, Real.cos_le_one] using h
  have e : Prod.mk p ⁻¹' chartRegion (goodRegion B hB) = {θ ∈ Ioc (-π) π | t ≤ cos (θ+a)} := by
    ext θ
    let x := azimuthKet p θ hp'
    change ((p ∈ Ioo 0 1 ∧ θ ∈ Ioc (-π) π) ∧
      latitudeVector p θ ∈ Subtype.val '' goodRegion B hB) ↔ _
    rw [← blochPoint_azimuthKet hp', Subtype.val_injective.mem_set_image,
      blochPoint_mem_iff, good_azimuthKet_iff, iff_cos]
    simp [hp,a]
  rw [e, arc_shift]
  have e' : {θ ∈ Icc (-π) π | t ≤ cos θ} =
      {θ ∈ Icc (-π) π | 0 ≤ latitudeSlack C p (cos θ)} := by
    ext θ
    exact and_congr_right fun _ ↦ (iff_cos θ).symm
  rw [e', good_azimuths C (realGauge_pos B hB) hg hp', Real.volume_real_Icc_of_le (by
    linarith [arccos_nonneg t])]
  change arccos t - -arccos t = 2*arccos t
  ring

/-- Exact good fraction for the ordinary Petz map. The phase threshold is evaluated
after making the upper off-diagonal entry of the reference real and nonnegative. -/
theorem goodFraction_eq_integral (B : QubitState) (hB : B.m.PosDef) :
    goodFraction B hB = ∫ p in (0 : ℝ)..1, arccos (phaseThreshold (realGauge B) p) / π := by
  rw [goodFraction, area_eq_latitude_integral (goodRegion_measurable B hB), sphere_area]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun p hp ↦ section_length B hB hp),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  ring

/-- The integrand in the exact area formula is integrable for every faithful reference. -/
theorem intervalIntegrable_good_arc (B : QubitState) (hB : B.m.PosDef) :
    IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π) volume 0 1 := by
  by_contra h
  have hz := goodFraction_eq_integral B hB
  rw [intervalIntegral.integral_undef h] at hz
  by_cases hd : B.m 0 1 = 0
  · rw [goodFraction_diagonal B hB hd] at hz
    exact one_ne_zero hz
  · linarith [goodFraction_gt_half B hB hd]

end PetzPinching
