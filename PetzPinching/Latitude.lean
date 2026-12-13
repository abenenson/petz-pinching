import PetzPinching.Area

/-! # Phase threshold and exact length of a good latitude -/

noncomputable section
open Set MeasureTheory
open scoped ComplexOrder
namespace PetzPinching

/-- Least good phase cosine on the latitude with pinching probability `p`.
Use `realGauge` first. For nonzero coherence this is the cutoff for the cosine of the
relative phase shifted by the argument of the upper off-diagonal entry. -/
def phaseThreshold (B : QubitState) (p : ℝ) : ℝ :=
  sInf {z ∈ Icc (-1 : ℝ) 1 | 0 ≤ latitudeSlack B p z}

private theorem continuousOn_phase (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Icc 0 1) : ContinuousOn (latitudeSlack B p) (Icc (-1) 1) := by
  rcases hp.1.eq_or_lt with rfl | h
  · change ContinuousOn (fun z ↦ latitudeSlack B 0 z) _
    simpa [latitudeSlack, quadratic] using (continuousOn_const (c := latitudeSlack B 0 0) (s := Icc (-1 : ℝ) 1))
  rcases hp.2.eq_or_lt with rfl | h'
  · change ContinuousOn (fun z ↦ latitudeSlack B 1 z) _
    simpa [latitudeSlack, quadratic] using (continuousOn_const (c := latitudeSlack B 1 0) (s := Icc (-1 : ℝ) 1))
  have hq (T : QubitObservable) : Continuous (quadratic T p) := by unfold quadratic; fun_prop
  exact (((hq _).continuousOn.log fun z hz ↦
    (recovery_quadratic_pos B hB hg ⟨h,h'⟩ hz).ne').sub (hq _).continuousOn).sub
    continuousOn_const

/-- The whole good set of phase cosines is a single closed interval, including at the poles. -/
theorem good_cosines (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Icc 0 1) :
    {z ∈ Icc (-1 : ℝ) 1 | 0 ≤ latitudeSlack B p z} = Icc (phaseThreshold B p) 1 := by
  let s := {z ∈ Icc (-1 : ℝ) 1 | 0 ≤ latitudeSlack B p z}
  have h1 : 1 ∈ s := ⟨⟨by norm_num, le_rfl⟩, latitudeSlack_one_nonneg B hB hg p hp⟩
  have hb : BddBelow s := ⟨-1, fun _ hz ↦ hz.1.1⟩
  have hc : IsClosed s := isClosed_Icc.isClosed_le continuousOn_const (continuousOn_phase B hB hg hp)
  have ht := hc.csInf_mem ⟨1,h1⟩ hb
  exact Subset.antisymm (fun _ hz ↦ ⟨csInf_le hb hz,hz.1.2⟩)
    (((latitudeSlack_concave B hB hg p hp).convex_ge 0).ordConnected.out ht h1)

theorem phaseThreshold_mem (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Icc 0 1) : phaseThreshold B p ∈ Icc (-1) 0 := by
  have h0 : (0 : ℝ) ∈ {z ∈ Icc (-1 : ℝ) 1 | 0 ≤ latitudeSlack B p z} :=
    ⟨⟨by norm_num,by norm_num⟩, latitudeSlack_zero_nonneg B hB hg p hp⟩
  exact ⟨le_csInf ⟨0,h0⟩ (fun _ hz ↦ hz.1.1), csInf_le ⟨-1, fun _ hz ↦ hz.1.1⟩ h0⟩

/-- In a centered period, the good azimuths fill the closed arc of this half-length. -/
theorem good_azimuths (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Icc 0 1) :
    {θ ∈ Icc (-Real.pi) Real.pi | 0 ≤ latitudeSlack B p (Real.cos θ)} =
      Icc (-Real.arccos (phaseThreshold B p)) (Real.arccos (phaseThreshold B p)) := by
  let t := phaseThreshold B p
  have ht := phaseThreshold_mem B hB hg hp
  have hc : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1 (ht.2.trans zero_le_one)
  ext θ
  have e := Set.ext_iff.mp (good_cosines B hB hg hp) (Real.cos θ)
  simp only [mem_ofPred_eq, mem_Icc, Real.neg_one_le_cos, Real.cos_le_one,
    and_self, true_and, and_true] at e
  change (θ ∈ Icc (-Real.pi) Real.pi ∧ 0 ≤ latitudeSlack B p (Real.cos θ)) ↔
    -Real.arccos t ≤ θ ∧ θ ≤ Real.arccos t
  rw [← abs_le]
  constructor
  · rintro ⟨hθ, hgθ⟩
    have hθ' := abs_le.mpr hθ
    apply (Real.strictAntiOn_cos.le_iff_ge
      ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ ⟨abs_nonneg θ,hθ'⟩).mp
    simpa only [hc,Real.cos_abs] using e.mp hgθ
  · intro h
    refine ⟨abs_le.mp (h.trans (Real.arccos_le_pi t)), e.mpr ?_⟩
    change t ≤ Real.cos θ
    rw [← hc, ← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) h

/-- Normalized Lebesgue length of the good azimuths at fixed latitude. -/
theorem latitude_fraction (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Icc 0 1) :
    volume.real {θ ∈ Icc (-Real.pi) Real.pi | 0 ≤ latitudeSlack B p (Real.cos θ)} / (2 * Real.pi) =
      Real.arccos (phaseThreshold B p) / Real.pi := by
  rw [good_azimuths B hB hg hp, Real.volume_real_Icc_of_le (by linarith [Real.arccos_nonneg (phaseThreshold B p)])]
  ring

end PetzPinching
