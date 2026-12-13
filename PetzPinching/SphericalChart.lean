import PetzPinching.Area
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Equal-area latitude and azimuth coordinates on the Bloch sphere -/

noncomputable section
open Real Set MeasureTheory
open scoped Matrix ENNReal Pointwise
namespace PetzPinching

private abbrev Triple := Fin 3 → ℝ
private def height (p : ℝ) := 2*p-1
private def width (p : ℝ) := √(1-height p^2)

private theorem width_sq {p : ℝ} (hp : p ∈ Icc 0 1) :
    width p ^ 2 + height p ^ 2 = 1 := by
  rw [width, Real.sq_sqrt (by unfold height; nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)])]
  ring

private theorem width_pos {p : ℝ} (hp : p ∈ Ioo 0 1) : 0 < width p := by
  apply Real.sqrt_pos.mpr
  unfold height
  nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]

/-- The Bloch vector at pinching probability `p` and azimuth `θ`. -/
def latitudeVector (p θ : ℝ) : BlochSpace :=
  WithLp.toLp 2 ![width p * cos θ, width p * sin θ, height p]

theorem latitudeVector_norm {p : ℝ} (hp : p ∈ Icc 0 1) (θ : ℝ) :
    ‖latitudeVector p θ‖ = 1 := by
  have e := EuclideanSpace.norm_sq_eq (latitudeVector p θ)
  simp [latitudeVector, Fin.sum_univ_three] at e
  change ‖latitudeVector p θ‖^2 = (width p * cos θ)^2 + (width p * sin θ)^2 + height p^2 at e
  nlinarith [width_sq hp,
    congrArg (fun t ↦ width p ^ 2 * t) (Real.sin_sq_add_cos_sq θ), norm_nonneg (latitudeVector p θ)]

theorem blochPoint_azimuthKet {p : ℝ} (hp : p ∈ Icc 0 1) (θ : ℝ) :
    (blochPoint (azimuthKet p θ hp)).val = latitudeVector p θ := by
  have hw : width p = 2*√p*√(1-p) := by
    have hs := Real.sq_sqrt hp.1
    have ht := Real.sq_sqrt (sub_nonneg.mpr hp.2)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, hs, ht]
    change width p^2 = _
    have h := width_sq hp
    unfold height at h
    nlinarith
  ext i
  fin_cases i <;> simp [blochPoint, azimuthKet, Ket.coe_fun_eq, latitudeVector, hw,
    height, Real.sq_sqrt hp.1, Complex.mul_re, Complex.mul_im] <;> ring

private def solid (v : Triple) : Triple := v 0 • (latitudeVector (v 1) (v 2)).ofLp

private def cell : Set Triple :=
  {v | v 0 ∈ Ioo 0 1 ∧ v 1 ∈ Ioo 0 1 ∧ v 2 ∈ Ioc (-π) π}

private theorem solid_inj : InjOn solid cell := by
  intro x hx y hy he
  have rad (v : Triple) (hv : v ∈ cell) : ‖WithLp.toLp 2 (solid v)‖ = v 0 := by
    change ‖v 0 • latitudeVector (v 1) (v 2)‖ = v 0
    rw [norm_smul, latitudeVector_norm (Ioo_subset_Icc_self hv.2.1), mul_one,
      Real.norm_of_nonneg hv.1.1.le]
  have er : x 0 = y 0 := (rad x hx).symm.trans ((congrArg (fun t ↦ ‖WithLp.toLp 2 t‖) he).trans (rad y hy))
  have coord (i : Fin 3) : (latitudeVector (x 1) (x 2)) i = (latitudeVector (y 1) (y 2)) i := by
    have hi := congrFun he i
    change x 0 * _ = y 0 * _ at hi
    rw [← er] at hi
    exact mul_left_cancel₀ hx.1.1.ne' hi
  have eh : x 1 = y 1 := by
    have := coord 2
    change 2*x 1-1 = 2*y 1-1 at this
    linarith
  have ec := coord 0
  have es := coord 1
  change width (x 1) * cos (x 2) = width (y 1) * cos (y 2) at ec
  change width (x 1) * sin (x 2) = width (y 1) * sin (y 2) at es
  rw [← eh] at ec es
  have w := (width_pos hx.2.1).ne'
  have ea : x 2 = y 2 := by
    rw [← Complex.arg_cos_add_sin_mul_I hx.2.2, ← Complex.arg_cos_add_sin_mul_I hy.2.2,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      mul_left_cancel₀ w ec, mul_left_cancel₀ w es]
  funext i
  fin_cases i <;> assumption

private theorem solid_jacobian (v : Triple) (hv : v ∈ cell) :
    ∃ D : Triple →L[ℝ] Triple, HasFDerivAt solid D v ∧ |D.det| = 2*(v 0)^2 := by
  let r := v 0
  let p := v 1
  let θ := v 2
  let H := height p
  let W := width p
  let P (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hi (i : Fin 3) : HasFDerivAt (fun u : Triple ↦ u i) (P i) v := hasFDerivAt_apply i v
  have hh := ((hi 1).const_mul 2).sub_const 1
  have hw0 : 1-H^2 ≠ 0 := by
    have := Real.sqrt_pos.mp (width_pos hv.2.1)
    exact this.ne'
  have hw := (Real.hasDerivAt_sqrt hw0).comp_hasFDerivAt v ((hh.pow 2).const_sub 1)
  have hc := (Real.hasDerivAt_cos θ).comp_hasFDerivAt v (hi 2)
  have hs := (Real.hasDerivAt_sin θ).comp_hasFDerivAt v (hi 2)
  let row (i : Fin 3) := fderiv ℝ (fun u ↦ solid u i) v
  let D := ContinuousLinearMap.pi row
  have h0 := (hi 0).mul (hw.mul hc)
  have h1 := (hi 0).mul (hw.mul hs)
  have h2 := (hi 0).mul hh
  have hD : HasFDerivAt solid D v := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h0.differentiableAt.hasFDerivAt
    · exact h1.differentiableAt.hasFDerivAt
    · exact h2.differentiableAt.hasFDerivAt
  refine ⟨D,hD,?_⟩
  have e0 := h0.fderiv
  have e1 := h1.fderiv
  have e2 := h2.fderiv
  change row 0 = _ at e0
  change row 1 = _ at e1
  change row 2 = _ at e2
  change |LinearMap.det D.toLinearMap| = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, D, e0, e1, e2, P, smul_eq_mul]
  change |_| = 2 * r^2
  have hW : 0 < W := width_pos hv.2.1
  have hWH : W^2 + H^2 = 1 := width_sq (Ioo_subset_Icc_self hv.2.1)
  -- The longitudinal derivative has the opposite orientation to increasing colatitude.
  calc
    _ = |-(2*r^2)*(W^2+H^2)*(sin θ^2+cos θ^2)| := by
      congr 1
      dsimp [W,H,r,p,θ,width,height] at hW ⊢
      field_simp [hW.ne']
      ring
    _ = _ := by rw [hWH, Real.sin_sq_add_cos_sq]; simp [abs_of_nonneg (sq_nonneg r)]

private def unpack : Triple ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

private theorem unpack_preserves : MeasurePreserving unpack volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

private def strip : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioc (-π) π

/-- Latitude and longitude parameters whose Bloch vector belongs to the given sphere set. -/
def chartRegion (s : Set BlochSphere) : Set (ℝ × ℝ) :=
  strip ∩ (fun q ↦ latitudeVector q.1 q.2) ⁻¹' (Subtype.val '' s)

private theorem chart_meas {s : Set BlochSphere} (hs : MeasurableSet s) :
    MeasurableSet (chartRegion s) := by
  have hc : Continuous (fun q : ℝ × ℝ ↦ latitudeVector q.1 q.2) := by
    unfold latitudeVector width height
    fun_prop
  exact (measurableSet_Ioo.prod measurableSet_Ioc).inter
    (hc.measurable ((MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet)).measurableSet_image.mpr hs))

private theorem radial_integral : ∫ r in Ioo (0 : ℝ) 1, 2*r^2 = 2/3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

private theorem chart_lower {s : Set BlochSphere} (hs : MeasurableSet s) :
    2 * volume.real (chartRegion s) ≤ (volume : Measure BlochSpace).toSphere.real s := by
  let A := chartRegion s
  let V := unpack ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ A)
  have hV : MeasurableSet V := unpack.measurable (measurableSet_Ioo.prod (chart_meas hs))
  have hcell : V ⊆ cell := fun v hv ↦ ⟨hv.1,hv.2.1⟩
  let D (v : Triple) := fderiv ℝ solid v
  have hD (v : Triple) (hv : v ∈ V) : HasFDerivAt solid (D v) v ∧ |(D v).det| = 2*(v 0)^2 := by
    obtain ⟨L,hL,hdet⟩ := solid_jacobian v (hcell hv)
    exact ⟨hL.differentiableAt.hasFDerivAt, by simpa only [D, hL.fderiv] using hdet⟩
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume hV
    (fun v hv ↦ (hD v hv).1.hasFDerivWithinAt) (solid_inj.mono hcell) (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at e
  have ei : volume.real (solid '' V) = (2/3) * volume.real A := by
    rw [e]
    calc
      _ = ∫ v in V, 2*(v 0)^2 := setIntegral_congr_fun hV fun v hv ↦ (hD v hv).2
      _ = ∫ q in Ioo (0 : ℝ) 1 ×ˢ A, (2*q.1^2)*1 := by
        simp only [mul_one]
        exact unpack_preserves.setIntegral_preimage_emb unpack.measurableEmbedding
          (fun q ↦ 2*q.1^2) (Ioo (0 : ℝ) 1 ×ˢ A)
      _ = _ := by
        rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ ↦ 2*r^2) (fun _ ↦ (1 : ℝ)),
          radial_integral, setIntegral_const, smul_eq_mul, mul_one]
  let C : Set BlochSpace := Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hcone : WithLp.toLp 2 '' (solid '' V) ⊆ C := by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v 0,hv.1,latitudeVector (v 1) (v 2),hv.2.2,rfl⟩
  have hb : C ⊆ Metric.ball 0 1 := by
    rintro _ ⟨r,hr,_,⟨n,_,rfl⟩,rfl⟩
    simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le] using hr.2
  have he := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_image_emb
    (MeasurableEquiv.toLp 2 Triple).measurableEmbedding (fun _ ↦ (1 : ℝ)) (solid '' V)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at he
  have hn := measureReal_mono (μ := volume) hcone ((measure_mono hb).trans_lt measure_ball_lt_top).ne
  rw [he, ei] at hn
  have harea := congrArg ENNReal.toReal (Measure.toSphere_apply' (volume : Measure BlochSpace) hs)
  change (volume : Measure BlochSpace).toSphere.real s = _ at harea
  simp [← measureReal_def] at harea
  change _ = 3 * volume.real C at harea
  linarith

private theorem strip_finite : volume strip ≠ ∞ := by
  rw [strip, Measure.volume_eq_prod, Measure.prod_prod]
  rw [Real.volume_Ioo, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem strip_area : volume.real strip = 2*π := by
  rw [strip, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le zero_le_one,
    Real.volume_real_Ioc_of_le (neg_le_self Real.pi_pos.le)]
  ring

theorem sphere_area : (volume : Measure BlochSpace).toSphere.real univ = 4*π := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity)]
  ring

/-- Archimedes' equal-area formula in pinching-probability and azimuth coordinates,
for every Borel set of Bloch vectors. -/
theorem area_eq_chart {s : Set BlochSphere} (hs : MeasurableSet s) :
    (volume : Measure BlochSpace).toSphere.real s = 2 * volume.real (chartRegion s) := by
  have he : chartRegion sᶜ = strip \ chartRegion s := by
    ext q
    by_cases hq : q ∈ strip
    · let n : BlochSphere := ⟨latitudeVector q.1 q.2, by
        simpa [Metric.mem_sphere, dist_zero_right] using latitudeVector_norm (Ioo_subset_Icc_self hq.1) q.2⟩
      have h (a : Set BlochSphere) : q ∈ chartRegion a ↔ n ∈ a := by
        change (q ∈ strip ∧ n.val ∈ Subtype.val '' a) ↔ _
        simp [hq]
      rw [h, mem_sdiff, h]
      simp [hq]
    · simp [chartRegion,hq]
  have hc := chart_lower hs.compl
  rw [he, measureReal_sdiff (show chartRegion s ⊆ strip from inter_subset_left) (chart_meas hs) strip_finite, strip_area] at hc
  have ht := measureReal_add_measureReal_compl (μ := (volume : Measure BlochSpace).toSphere) hs
  rw [sphere_area] at ht
  exact le_antisymm (by linarith) (chart_lower hs)

/-- Area as an integral of ordinary Lebesgue lengths of the azimuthal sections. -/
theorem area_eq_latitude_integral {s : Set BlochSphere} (hs : MeasurableSet s) :
    (volume : Measure BlochSpace).toSphere.real s =
      2 * ∫ p in Ioo (0 : ℝ) 1, volume.real (Prod.mk p ⁻¹' chartRegion s) := by
  rw [area_eq_chart hs]
  congr 1
  let A := chartRegion s
  have hA := chart_meas hs
  have hfin : volume A ≠ ∞ := measure_ne_top_of_subset inter_subset_left strip_finite
  calc
    volume.real A = ∫ p, volume.real (Prod.mk p ⁻¹' A) := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hA]
      exact (integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
        (Measure.ae_measure_lt_top hA hfin)).symm
    _ = _ := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro p hp
      have : Prod.mk p ⁻¹' chartRegion s = ∅ := eq_empty_iff_forall_notMem.mpr fun θ h ↦ hp h.1.1
      change volume.real (Prod.mk p ⁻¹' chartRegion s) = 0
      rw [this, measureReal_empty]

end PetzPinching
