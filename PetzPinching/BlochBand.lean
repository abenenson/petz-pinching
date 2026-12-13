import PetzPinching.SphericalBand
import PetzPinching.MargenauHill
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # The Bloch-band refinement for pure qubits -/

noncomputable section
open Real MeasureTheory Set ComplexConjugate
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
namespace PetzPinching

/-- Bloch-sphere eigenaxis oriented toward the first eigenket. -/
def referenceAxis (B : QubitState) : BlochSpace := (blochPoint (referenceEigenket B 0)).val

/-- Angle of the pinching and reference axes in real three-dimensional Bloch space. -/
def axisAngle (B : QubitState) : ℝ := InnerProductGeometry.angle pinchingAxis (referenceAxis B)

private theorem axis_norm (B : QubitState) : ‖referenceAxis B‖ = 1 := by simp [referenceAxis]

private theorem qubit_cases (i : Qubit) : i = 0 ∨ i = 1 := by fin_cases i <;> decide

private def ampCross (x : Ket Qubit) : ℂ := conj (x 0)*x 1

private theorem mh_component (x : Ket Qubit) (B : QubitState) (i : Qubit) :
    margenauHill x B i 0 =
      ‖x i‖^2 * ‖referenceEigenket B 0 i‖^2 +
        (ampCross x * conj (ampCross (referenceEigenket B 0))).re := by
  let e := referenceEigenket B 0
  change (conj (x i) * (⟪WithLp.toLp 2 e.vec, WithLp.toLp 2 x.vec⟫_ℂ * e i)).re = _
  change _ = ‖x i‖^2 * ‖e i‖^2 + (ampCross x * conj (ampCross e)).re
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  rcases qubit_cases i with rfl | rfl <;> simp only [ampCross, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Ket.coe_fun_eq, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

private theorem bloch_dot (x e : Ket Qubit) :
    ⟪(blochPoint e).val,(blochPoint x).val⟫_ℝ =
      4*(ampCross x * conj (ampCross e)).re +
      (2*‖x 0‖^2-1)*(2*‖e 0‖^2-1) := by
  simp [blochPoint, PiLp.inner_apply, Fin.sum_univ_three, ampCross, Complex.mul_re]
  ring

/-- The two symmetric bands whose intersection has nonnegative quasiprobabilities. -/
def eigenBands (B : QubitState) : Set BlochSphere :=
  let v := pinchingAxis + referenceAxis B
  let w := pinchingAxis - referenceAxis B
  sphericalBand v (‖v‖^2/2) ∩ sphericalBand w (‖w‖^2/2)

theorem eigenBands_iff (x : Ket Qubit) (B : QubitState) :
    blochPoint x ∈ eigenBands B ↔ ∀ i j, 0 ≤ margenauHill x B i j := by
  let e := referenceEigenket B 0
  let n := (blochPoint x).val
  let b := referenceAxis B
  let T := (ampCross x * conj (ampCross e)).re
  let p := ‖x 0‖^2
  let k := ‖e 0‖^2
  have x1 : ‖x 1‖^2 = 1-p := by
    have he : ‖x 0‖^2+‖x 1‖^2 = 1 := by simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
    dsimp [p]; linarith
  have e1 : ‖e 1‖^2 = 1-k := by
    have he : ‖e 0‖^2+‖e 1‖^2 = 1 := by simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using e.normalized'
    dsimp [k]; linarith
  have r0 := margenauHill_row x B 0
  have r1 := margenauHill_row x B 1
  simp only [Fin.sum_univ_two, pure_weight] at r0 r1
  change _ = p at r0
  rw [x1] at r1
  have h00 : margenauHill x B 0 0 = p*k + T := mh_component x B 0
  have h10 : margenauHill x B 1 0 = (1-p)*(1-k) + T := by
    rw [← x1, ← e1]; exact mh_component x B 1
  have hpn : ⟪pinchingAxis,n⟫_ℝ = 2*p-1 := pinchingAxis_inner _
  have hpb : ⟪pinchingAxis,b⟫_ℝ = 2*k-1 := pinchingAxis_inner _
  have hbn : ⟪b,n⟫_ℝ = 4*T+(2*p-1)*(2*k-1) := bloch_dot x e
  change (|⟪pinchingAxis+b,n⟫_ℝ| ≤ ‖pinchingAxis+b‖^2/2 ∧
    |⟪pinchingAxis-b,n⟫_ℝ| ≤ ‖pinchingAxis-b‖^2/2) ↔ _
  rw [inner_add_left,inner_sub_left,norm_add_sq_real,norm_sub_sq_real,
    pinchingAxis_norm, show ‖b‖ = 1 from axis_norm B,hpn,hpb,hbn,abs_le,abs_le]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ i j
    rcases qubit_cases i with rfl | rfl <;>
      rcases qubit_cases j with rfl | rfl <;> linarith only [h₁,h₂,h₃,h₄,h00,h10,r0,r1]
  · intro h
    exact ⟨⟨by linarith only [h 0 0,h00], by linarith only [h 1 1,h10,r1]⟩,
      ⟨by linarith only [h 0 1,h00,r0], by linarith only [h 1 0,h10]⟩⟩

theorem good_of_eigenBands (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hx : blochPoint x ∈ eigenBands B) : Good x B hB :=
  good_of_margenauHill x B hB ((eigenBands_iff x B).mp hx)

/-- The Bloch angle is twice the angle between the first computational ket and
the chosen eigenket, whose overlap modulus is its first amplitude norm. -/
theorem axisAngle_eq_twice (B : QubitState) :
    axisAngle B = 2 * arccos ‖referenceEigenket B 0 0‖ := by
  let γ := axisAngle B
  have h0 : 0 ≤ γ := InnerProductGeometry.angle_nonneg _ _
  have hπ : γ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have he : cos γ = 2*‖referenceEigenket B 0 0‖^2-1 :=
    (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one pinchingAxis_norm (axis_norm B)).symm.trans
      (pinchingAxis_inner _)
  have hc : cos (γ/2) = ‖referenceEigenket B 0 0‖ := by
    rw [cos_half (by linarith [pi_pos]) hπ, he,
      show (1+(2*‖referenceEigenket B 0 0‖^2-1))/2 = ‖referenceEigenket B 0 0‖^2 by ring,
      sqrt_sq (norm_nonneg _)]
  rw [← hc, arccos_cos (by positivity) (by linarith [pi_pos])]
  change γ = _
  ring

private theorem half_widths (B : QubitState) :
    ‖pinchingAxis+referenceAxis B‖/2 = cos (axisAngle B/2) ∧
    ‖pinchingAxis-referenceAxis B‖/2 = sin (axisAngle B/2) := by
  let b := referenceAxis B
  let γ := axisAngle B
  have h0 : 0 ≤ γ := InnerProductGeometry.angle_nonneg _ _
  have hπ : γ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hcos : ⟪pinchingAxis,b⟫_ℝ = cos γ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one pinchingAxis_norm (axis_norm B)
  have h₁ := norm_add_sq_real pinchingAxis b
  have h₂ := norm_sub_sq_real pinchingAxis b
  rw [pinchingAxis_norm, axis_norm B, hcos] at h₁ h₂
  change ‖pinchingAxis+b‖/2 = cos (γ/2) ∧ ‖pinchingAxis-b‖/2 = sin (γ/2)
  rw [cos_half (by linarith [pi_pos]) hπ, sin_half_eq_sqrt h0 (by linarith [pi_pos])]
  constructor
  · apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by linarith [neg_one_le_cos γ])]
    nlinarith
  · apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by linarith [cos_le_one γ])]
    nlinarith

/-- Good fraction for pure inputs, as a function of the angle between the pinching
axis and the reference eigenaxis on the Bloch sphere. -/
theorem goodFraction_blochBand (B : QubitState) (hB : B.m.PosDef) :
    (Real.cos (axisAngle B / 2) + Real.sin (axisAngle B / 2)) / 2 ≤ goodFraction B hB := by
  let μ := (volume : Measure BlochSpace).toSphere
  let v := pinchingAxis + referenceAxis B
  let w := pinchingAxis - referenceAxis B
  let V := sphericalBand v (‖v‖^2/2)
  let W := sphericalBand w (‖w‖^2/2)
  let g := goodRegion B hB
  have hv : ‖v‖ ≤ 2 := (norm_add_le pinchingAxis (referenceAxis B)).trans_eq
    (by norm_num [pinchingAxis_norm, axis_norm])
  have hw : ‖w‖ ≤ 2 := (norm_sub_le pinchingAxis (referenceAxis B)).trans_eq
    (by norm_num [pinchingAxis_norm, axis_norm])
  have hV : 4*π*(‖v‖/2) ≤ μ.real V := scaledBand_area_lower v hv
  have hW : 4*π*(‖w‖/2) ≤ μ.real W := scaledBand_area_lower w hw
  have hb : V ∩ W ⊆ g := by
    intro n hn
    apply good_of_eigenBands
    rwa [blochPoint_blochKet]
  have ha : V ∩ W ⊆ g ∩ anti ⁻¹' g := by
    intro n hn
    refine ⟨hb hn,hb ?_⟩
    change |⟪v,-n.val⟫_ℝ| ≤ _ ∧ |⟪w,-n.val⟫_ℝ| ≤ _
    simpa only [inner_neg_right,abs_neg] using
      (show |⟪v,n.val⟫_ℝ| ≤ ‖v‖^2/2 ∧ |⟪w,n.val⟫_ℝ| ≤ ‖w‖^2/2 from hn)
  have hinter := measureReal_mono (μ := μ) ha
  have hUnion := measureReal_union_add_inter (μ := μ) (s := V) (sphericalBand_measurable w (‖w‖^2/2))
  change μ.real (V ∪ W) + μ.real (V ∩ W) = μ.real V + μ.real W at hUnion
  have hmax := measureReal_mono (μ := μ) (subset_univ (V ∪ W))
  have hpair := area_good_antipodal B hB
  change μ.real univ + μ.real (g ∩ anti ⁻¹' g) = 2*μ.real g at hpair
  have htotal : μ.real univ = 4*π := sphere_area
  obtain ⟨hcos,hsin⟩ := half_widths B
  change ‖v‖/2 = _ at hcos
  change ‖w‖/2 = _ at hsin
  rw [hcos] at hV
  rw [hsin] at hW
  change _ ≤ μ.real g / μ.real univ
  rw [htotal, le_div_iff₀ (by positivity)]
  linarith only [hV,hW,hinter,hUnion,hmax,hpair,htotal]

end PetzPinching
