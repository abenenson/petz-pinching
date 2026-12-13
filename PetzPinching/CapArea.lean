import PetzPinching.Cap

/-! # The chord refinement of the uniform bound

On a latitude `p > 1/2` nearer to the heavier diagonal entry, the antipodal estimate at `z = -1`
and the boundary estimate at `z = 0` interpolate by concavity: every phase cosine
`z ≥ -chordRatio p` is good. Integrating the certified arcs gives

`1/2 + (1/π) ∫_{1/2}^{1} arcsin (chordRatio p) dp ≤ goodFraction B`

for every faithful reference. Numerically the left side is `0.6409…`.
-/

noncomputable section
open Real MeasureTheory Set
open scoped ComplexOrder
namespace PetzPinching

/-- Shannon entropy dominates collision entropy. -/
theorem boundaryBound_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 ≤ boundaryBound p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq)
    hp.le hq.le (by ring : p + (1 - p) = 1)
  simp only [smul_eq_mul] at hc
  unfold boundaryBound
  rw [show p ^ 2 + (1 - p) ^ 2 = p * p + (1 - p) * (1 - p) by ring]
  linarith

/-- The boundary bound is symmetric under exchanging the two pinching outcomes. -/
theorem boundaryBound_one_sub (p : ℝ) : boundaryBound (1 - p) = boundaryBound p := by
  unfold boundaryBound
  rw [sub_sub_cancel]
  ring_nf

/-- The two universal bounds differ by `log (1 + ((1 - p) / p) ^ 2) > 0`. -/
theorem antipodalBound_lt_boundaryBound {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    antipodalBound p < boundaryBound p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h : Real.log (p ^ 2) < Real.log (p ^ 2 + (1 - p) ^ 2) :=
    Real.log_lt_log (by positivity) (by nlinarith [sq_pos_of_pos hq])
  rw [Real.log_pow] at h
  push_cast at h
  unfold antipodalBound boundaryBound
  rw [Real.log_div hp.ne' hq.ne']
  linarith

/-- Magnitude of the negative phase-cosine cutoff certified by the chord between the two bounds. -/
def chordRatio (p : ℝ) : ℝ :=
  min 1 (boundaryBound p / (boundaryBound p - antipodalBound p))

theorem chordRatio_mem {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : chordRatio p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (boundaryBound_nonneg hp hp1)
    (sub_pos.mpr (antipodalBound_lt_boundaryBound hp hp1)).le), min_le_left _ _⟩

/-- At the phase cosine `-chordRatio p` the chord between the two bounds is nonnegative. -/
theorem chord_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ chordRatio p * antipodalBound p + (1 - chordRatio p) * boundaryBound p := by
  have hd := sub_pos.mpr (antipodalBound_lt_boundaryBound hp hp1)
  have h : chordRatio p * (boundaryBound p - antipodalBound p) ≤ boundaryBound p := by
    have h' := mul_le_mul_of_nonneg_right
      (min_le_right 1 (boundaryBound p / (boundaryBound p - antipodalBound p))) hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at h'
  linarith

theorem measurable_chordRatio : Measurable chordRatio := by
  unfold chordRatio boundaryBound antipodalBound
  fun_prop

/-- A measurable function composed with `arcsin` is interval integrable. -/
theorem intervalIntegrable_arcsin_comp {u : ℝ → ℝ} (hu : Measurable u) (a b : ℝ) :
    IntervalIntegrable (fun p ↦ arcsin (u p)) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp) (Real.measurable_arcsin.comp hu).aestronglyMeasurable
    (π / 2) (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩

/-- A threshold at most `-τ` leaves a good arc of normalized length `1/2 + arcsin τ / π`. -/
theorem arc_ge_of_threshold_le {t τ : ℝ} (h : t ≤ -τ) :
    1 / 2 + arcsin τ / π ≤ arccos t / π := by
  have h1 : arccos (-τ) ≤ arccos t := Real.arccos_le_arccos h
  rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin] at h1
  rw [le_div_iff₀ Real.pi_pos]
  have e : (1 / 2 + arcsin τ / π) * π = π / 2 + arcsin τ := by
    field_simp
  rw [e]
  linarith

/-- The mirror image of `latitudeSlack_ge_chord` for latitudes nearer to `e₁` when `B₁₁ ≥ B₀₀`. -/
theorem latitudeSlack_ge_chord_south (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 0 ≤ weight B 1) {p : ℝ} (hp : 0 < p) (hp1 : p < 1 / 2)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 0) :
    (-z) * antipodalBound (1 - p) + (1 + z) * boundaryBound p ≤ latitudeSlack B p z := by
  have e := (latitudeSlack_concave B hB hg p ⟨hp.le, by linarith⟩).2
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ -z by linarith [hz.2]) (show 0 ≤ 1 + z by linarith [hz.1])
    (show -z + (1 + z) = 1 by ring)
  simp only [smul_eq_mul] at e
  rw [show -z * (-1) + (1 + z) * 0 = z by ring] at e
  have h1 := mul_le_mul_of_nonneg_left (latitudeSlack_neg_one_ge_south B hB hg hd hp hp1)
    (show 0 ≤ -z by linarith [hz.2])
  have h2 := mul_le_mul_of_nonneg_left (latitudeSlack_zero_ge B hB hp (by linarith))
    (show 0 ≤ 1 + z by linarith [hz.1])
  linarith

/-- **Uniform bound with the chord refinement.** For every faithful qubit reference the good
fraction is at least `1/2 + (1/π) ∫_{1/2}^{1} arcsin (chordRatio p) dp`. -/
theorem goodFraction_ge_chord (B : QubitState) (hB : B.m.PosDef) :
    1 / 2 + (∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p)) / π ≤ goodFraction B hB := by
  have hC : (realGauge B).m.PosDef := realGauge_pos B hB
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  have hint := intervalIntegrable_good_arc B hB
  have hhalf : ∀ p ∈ Icc (0 : ℝ) 1,
      1 / 2 ≤ arccos (phaseThreshold (realGauge B) p) / π := by
    intro p hp
    have ht := phaseThreshold_mem (realGauge B) hC hg hp
    have h : π / 2 ≤ arccos (phaseThreshold (realGauge B) p) := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos ht.2
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  have h1 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
      volume 0 (1 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
      volume (1 / 2) 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by simp))
  rw [goodFraction_eq_integral, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rcases le_total (weight B 1) (weight B 0) with hd | hd
  · have hd' : weight (realGauge B) 1 ≤ weight (realGauge B) 0 := by
      rw [weight_realGauge]
      exact hd
    have hgi := intervalIntegrable_arcsin_comp measurable_chordRatio (1 / 2) 1
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) h1
      (fun p hp ↦ hhalf p ⟨hp.1, by linarith [hp.2]⟩)
    have i2 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
      ((intervalIntegrable_const (c := (1 / 2 : ℝ))).add (hgi.div_const π)) h2
      (fun p hp ↦ by
        have hmem := chordRatio_mem (show 0 < p by linarith [hp.1]) hp.2
        refine arc_ge_of_threshold_le (phaseThreshold_le_of_chord (realGauge B) hC hg hd'
          hp.1 hp.2 ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ ?_)
        rw [neg_neg, ← sub_eq_add_neg]
        exact chord_nonneg (by linarith [hp.1]) hp.2)
    have e2 : ∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p) / π =
        (∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p)) / π :=
      intervalIntegral.integral_div π _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hgi.div_const π), e2] at i2
    rw [intervalIntegral.integral_const] at i1 i2
    simp only [smul_eq_mul] at i1 i2
    linarith
  · have hd' : weight (realGauge B) 0 ≤ weight (realGauge B) 1 := by
      rw [weight_realGauge]
      exact hd
    have hgi : IntervalIntegrable (fun p ↦ arcsin (chordRatio (1 - p))) volume 0 (1 / 2) :=
      intervalIntegrable_arcsin_comp (u := fun p ↦ chordRatio (1 - p))
        (measurable_chordRatio.comp (measurable_const.sub measurable_id)) 0 (1 / 2)
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) h2
      (fun p hp ↦ hhalf p ⟨by linarith [hp.1], hp.2⟩)
    have i1 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((intervalIntegrable_const (c := (1 / 2 : ℝ))).add (hgi.div_const π)) h1
      (fun p hp ↦ by
        have hq : 0 < 1 - p := by linarith [hp.2]
        have hq1 : 1 - p < 1 := by linarith [hp.1]
        have hmem := chordRatio_mem hq hq1
        refine arc_ge_of_threshold_le (csInf_le ⟨-1, fun _ hw ↦ hw.1.1⟩
          ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, le_trans ?_
            (latitudeSlack_ge_chord_south (realGauge B) hC hg hd' hp.1 hp.2
              (z := -chordRatio (1 - p)) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)⟩)
        rw [neg_neg, ← sub_eq_add_neg, ← boundaryBound_one_sub p]
        exact chord_nonneg hq hq1)
    have e : ∫ p in (0 : ℝ)..1 / 2, arcsin (chordRatio (1 - p)) =
        ∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p) := by
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2)
        (fun p ↦ arcsin (chordRatio p)) 1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
      exact h
    have e2 : ∫ p in (0 : ℝ)..1 / 2, arcsin (chordRatio (1 - p)) / π =
        (∫ p in (0 : ℝ)..1 / 2, arcsin (chordRatio (1 - p))) / π :=
      intervalIntegral.integral_div π _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hgi.div_const π), e2, e] at i1
    rw [intervalIntegral.integral_const] at i1 i2
    simp only [smul_eq_mul] at i1 i2
    linarith

/-- On the cap the chord certifies the whole latitude. -/
theorem chordRatio_eq_one {p : ℝ} (hp : 19 / 25 ≤ p) (hp1 : p < 1) : chordRatio p = 1 := by
  have hp0 : 0 < p := by linarith
  have hd := sub_pos.mpr (antipodalBound_lt_boundaryBound hp0 hp1)
  have hφ : 0 ≤ antipodalBound p := capSlack_nonneg hp hp1
  unfold chordRatio
  rw [min_eq_left]
  rw [le_div_iff₀ hd]
  linarith

/-- The cap alone contributes `(6/25) (π/2)` to the chord integral. -/
theorem chord_integral_ge :
    6 / 25 * (π / 2) ≤ ∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p) := by
  have hgi := intervalIntegrable_arcsin_comp measurable_chordRatio
  rw [← intervalIntegral.integral_add_adjacent_intervals (hgi (1 / 2) (19 / 25)) (hgi (19 / 25) 1)]
  have i1 : 0 ≤ ∫ p in (1 / 2 : ℝ)..(19 / 25), arcsin (chordRatio p) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun p hp ↦ Real.arcsin_nonneg.mpr
      (chordRatio_mem (by linarith [hp.1]) (by linarith [hp.2])).1)
  have i2 := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (by norm_num : (19 / 25 : ℝ) ≤ 1) (intervalIntegrable_const (c := π / 2)) (hgi (19 / 25) 1)
    (fun p hp ↦ by rw [chordRatio_eq_one hp.1.le hp.2, Real.arcsin_one])
  rw [intervalIntegral.integral_const] at i2
  simp only [smul_eq_mul] at i2
  linarith

/-- The chord bound is at least the cap bound `31/50`; in particular it is not vacuous. -/
theorem chord_bound_ge :
    (31 : ℝ) / 50 ≤ 1 / 2 + (∫ p in (1 / 2 : ℝ)..1, arcsin (chordRatio p)) / π := by
  have h := chord_integral_ge
  have e : (31 : ℝ) / 50 = 1 / 2 + 6 / 25 * (π / 2) / π := by
    field_simp
    norm_num
  rw [e]
  gcongr

end PetzPinching
