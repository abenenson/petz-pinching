import PetzPinching.SphericalChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Surface area of a symmetric spherical band in any orientation -/

noncomputable section
open Real Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Pointwise ENNReal
namespace PetzPinching

/-- North-pointing axis of the computational basis. -/
def pinchingAxis : BlochSpace := EuclideanSpace.single 2 1

theorem pinchingAxis_norm : ‖pinchingAxis‖ = 1 := by simp [pinchingAxis]

theorem pinchingAxis_inner (v : BlochSpace) : ⟪pinchingAxis,v⟫_ℝ = v 2 := by
  simp [pinchingAxis, EuclideanSpace.inner_single_left]

def sphericalBand (u : BlochSpace) (h : ℝ) : Set BlochSphere := {n | |⟪u,n.val⟫_ℝ| ≤ h}

theorem sphericalBand_measurable (u : BlochSpace) (h : ℝ) : MeasurableSet (sphericalBand u h) :=
  measurableSet_le (by fun_prop) measurable_const

/-- Action of a real linear isometry on unit Bloch vectors. -/
def onSphere (e : BlochSpace ≃ₗᵢ[ℝ] BlochSpace) (n : BlochSphere) : BlochSphere :=
  ⟨e n.val, by simp⟩

/-- Bloch surface area is invariant under every orthogonal transformation. -/
theorem area_isometry (e : BlochSpace ≃ₗᵢ[ℝ] BlochSpace) {s : Set BlochSphere}
    (hs : MeasurableSet s) : (volume : Measure BlochSpace).toSphere (onSphere e ⁻¹' s) =
      (volume : Measure BlochSpace).toSphere s := by
  have hc : Continuous (onSphere e) :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  rw [Measure.toSphere_apply' _ (hc.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let rad := Ioo (0 : ℝ) 1
  have he : rad • (Subtype.val '' (onSphere e ⁻¹' s)) =
      e ⁻¹' (rad • (Subtype.val '' s) : Set BlochSpace) := by
    ext y
    constructor
    · rintro ⟨r,hr,_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨onSphere e n,hn,rfl⟩,(e.map_smul _ _).symm⟩
    · rintro ⟨r,hr,_,⟨n,hn,rfl⟩,hh⟩
      refine ⟨r,hr,_,⟨onSphere e.symm n,?_,rfl⟩,?_⟩
      · change onSphere e (onSphere e.symm n) ∈ s
        simpa only [onSphere, e.apply_symm_apply] using hn
      · apply e.injective
        simpa only [map_smul, onSphere, e.apply_symm_apply] using hh
  change volume (rad • _) = volume (rad • _)
  rw [he]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

private theorem polarBand_area (h : ℝ) (hh : h ∈ Icc 0 1) :
    (volume : Measure BlochSpace).toSphere.real (sphericalBand pinchingAxis h) = 4*π*h := by
  rw [area_eq_chart (sphericalBand_measurable _ _)]
  let J := Icc ((1-h)/2) ((1+h)/2)
  have he : chartRegion (sphericalBand pinchingAxis h) =
      (Ioo (0 : ℝ) 1 ∩ J) ×ˢ Ioc (-π) π := by
    ext ⟨p,θ⟩
    by_cases hp : p ∈ Ioo (0 : ℝ) 1
    · let n := blochPoint (azimuthKet p θ (Ioo_subset_Icc_self hp))
      have hn : n.val = latitudeVector p θ := blochPoint_azimuthKet _ _
      change ((p ∈ Ioo 0 1 ∧ θ ∈ Ioc (-π) π) ∧ latitudeVector p θ ∈ Subtype.val '' _) ↔ _
      rw [← hn, Subtype.val_injective.mem_set_image]
      change _ ∧ |⟪pinchingAxis,n.val⟫_ℝ| ≤ h ↔ (p ∈ Ioo 0 1 ∧ p ∈ J) ∧ θ ∈ Ioc (-π) π
      rw [pinchingAxis_inner, hn]
      change _ ∧ |2*p-1| ≤ h ↔ _
      have ht : |2*p-1| ≤ h ↔ p ∈ J := by
        rw [abs_le]
        change _ ↔ (1-h)/2 ≤ p ∧ p ≤ (1+h)/2
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      rw [ht]
      tauto
    · change ((p ∈ Ioo 0 1 ∧ _) ∧ _) ↔ (p ∈ Ioo 0 1 ∧ _) ∧ _
      simp [hp]
  have hJ : J ⊆ Icc (0 : ℝ) 1 := by
    rintro p ⟨hp,hp'⟩
    constructor <;> linarith [hh.2]
  have hae : Ioo (0 : ℝ) 1 ∩ J =ᵐ[volume] J := by
    calc
      _ =ᵐ[volume] Icc (0 : ℝ) 1 ∩ J := Ioo_ae_eq_Icc.inter Filter.EventuallyEq.rfl
      _ = J := inter_eq_right.mpr hJ
  rw [he, Measure.volume_eq_prod, measureReal_prod_prod, measureReal_congr hae,
    Real.volume_real_Ioc_of_le (neg_le_self pi_pos.le), show volume.real J = (1+h)/2-(1-h)/2 from Real.volume_real_Icc_of_le (by linarith [hh.1])]
  ring

/-- Archimedes' band area in every orientation, with the usual unnormalized surface measure. -/
theorem sphericalBand_area (u : BlochSpace) (hu : ‖u‖ = 1) (h : ℝ) (hh : h ∈ Icc 0 1) :
    (volume : Measure BlochSpace).toSphere.real (sphericalBand u h) = 4*π*h := by
  let e := (ℝ ∙ (u-pinchingAxis))ᗮ.reflection
  have he : e u = pinchingAxis := Submodule.reflection_sub (hu.trans pinchingAxis_norm.symm)
  have hs : sphericalBand u h = onSphere e ⁻¹' sphericalBand pinchingAxis h := by
    ext n
    change |⟪u,n.val⟫_ℝ| ≤ h ↔ |⟪pinchingAxis,e n.val⟫_ℝ| ≤ h
    rw [← he, e.inner_map_map]
  rw [hs, measureReal_def, area_isometry e (sphericalBand_measurable _ _)]
  exact polarBand_area h hh

/-- A band written without dividing by the length of its normal. For the zero
normal it contains the entire sphere. -/
theorem scaledBand_area_lower (v : BlochSpace) (hv : ‖v‖ ≤ 2) :
    4*π*(‖v‖/2) ≤ (volume : Measure BlochSpace).toSphere.real (sphericalBand v (‖v‖^2/2)) := by
  by_cases hz : v = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hn.ne']
  have e : sphericalBand u (‖v‖/2) = sphericalBand v (‖v‖^2/2) := by
    ext n
    change |⟪‖v‖⁻¹ • v,n.val⟫_ℝ| ≤ _ ↔ |⟪v,n.val⟫_ℝ| ≤ _
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul, div_le_iff₀ hn]
    ring_nf
  rw [← e, sphericalBand_area u hu _ ⟨by positivity, by linarith⟩]

end PetzPinching
