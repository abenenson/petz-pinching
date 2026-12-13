import PetzPinching.LimitBoundCert
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Continuity, endpoint limits and attainment for the limiting probability -/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace PetzPinching

private theorem numerator_cont {ρ p : ℝ} (hρ : 0 < 1 + ρ) :
    ContinuousAt (fun r ↦ limitNumerator r p) ρ := by
  unfold limitNumerator
  apply ContinuousAt.sub
  · fun_prop
  · exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hρ.ne')).mul_const _)

private theorem ratio_cont {ρ p : ℝ} (hρ : 0 < ρ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun r ↦ limitRatio r p) ρ := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have h := hp.1
  exact (numerator_cont (by linarith)).div (by fun_prop) (by positivity)

private theorem weak_clip {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hne : p ≠ 1/2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 1 ≤ limitRatio ρ p := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have h := hp.1
  have ham := (geom_mean_lt_arith_mean2_weighted_iff_of_pos h hq h.le hq.le
    (by ring)).2 (show p ≠ 1-p by intro e; apply hne; linarith)
  have hn : 0 < limitNumerator 0 p := by simp [limitNumerator]; nlinarith
  have hd : ContinuousAt (fun r : ℝ ↦ 2 * √r * (1-p) * √(p*(1-p))) 0 := by fun_prop
  have he := (hd.tendsto.eventually_lt (numerator_cont (p := p) (ρ := 0) (by norm_num)).tendsto
    (by simpa using hn))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ he hρ
  change 0 < ρ at hρ
  exact (one_le_div (by positivity)).2 he.le

private theorem strong_clip {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ρ in atTop, 1 ≤ limitRatio ρ p := by
  let c := p^p * (1-p)^(1-p)
  let d := 2*(1-p)*√(p*(1-p))
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have h := hp.1
  have ht : Tendsto (fun ρ : ℝ ↦ 1+ρ) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have negpow (a : ℝ) (ha : a < 0) :
      Tendsto (fun ρ : ℝ ↦ (1+ρ)^a) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp ht
  have hi := (tendsto_inv_atTop_zero.comp ht).const_mul (p^2 + (1-p)^2-p)
  have hc := (negpow (p-1) (by linarith)).mul_const c
  have hd := (negpow (1/2-1) (by norm_num)).mul_const d
  have cmp := hd.eventually_lt ((hi.add (tendsto_const_nhds (x := p))).sub hc) (by simpa)
  filter_upwards [cmp, eventually_gt_atTop (0 : ℝ)] with ρ he hρ
  have ht' : 0 < 1+ρ := by linarith
  change (1+ρ)^(1/2-1 : ℝ)*d <
    (p^2+(1-p)^2-p)*(1+ρ)⁻¹ + p - (1+ρ)^(p-1)*c at he
  rw [rpow_sub_one ht'.ne', rpow_sub_one ht'.ne', ← sqrt_eq_rpow] at he
  field_simp [ht'.ne'] at he
  have hs := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (show ρ ≤ 1+ρ by linarith))
    (show 0 ≤ d by dsimp [d]; positivity)
  apply (one_le_div (by positivity)).2
  unfold limitNumerator
  dsimp [d,c] at *
  linarith

private theorem arc_dct {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ) (g : ℝ → ℝ)
    (hg : ∀ p ∈ Ioo (0 : ℝ) 1, p ≠ 1/2 →
      Tendsto (fun i ↦ arcsin (min 1 (limitRatio (r i) p))) l (𝓝 (g p))) :
    Tendsto (fun i ↦ limitFraction (r i)) l (𝓝 (1/2 + π⁻¹ * ∫ p in (0 : ℝ)..1, g p)) := by
  apply Tendsto.const_add
  apply Tendsto.const_mul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ π/2)
  · exact Eventually.of_forall fun i ↦
      (continuous_arcsin.measurable.comp (measurable_const.min (measurable_limitRatio _))).aestronglyMeasurable
  · exact Eventually.of_forall fun i ↦ ae_of_all _ fun p _ ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_pi_div_two_le_arcsin (min 1 (limitRatio (r i) p))],
        arcsin_le_pi_div_two _⟩
  · exact intervalIntegrable_const
  · have he : ∀ᵐ p ∂(volume : Measure ℝ), p ≠ 1 ∧ p ≠ 1/2 := by
      apply Filter.Eventually.and <;> simp [ae_iff]
    filter_upwards [he] with p hp hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact hg p ⟨hmem.1,lt_of_le_of_ne hmem.2 hp.1⟩ hp.2

/-- The limiting good fraction varies continuously at every positive parameter. -/
theorem continuousOn_limitFraction : ContinuousOn limitFraction (Ioi 0) := by
  intro ρ hρ
  apply ContinuousAt.continuousWithinAt
  exact arc_dct id _ fun p hp _ ↦
    continuous_arcsin.continuousAt.comp (continuousAt_const.min (ratio_cont hρ hp))

private theorem tail_of_clip {l : Filter ℝ} [l.IsCountablyGenerated]
    (h : ∀ p ∈ Ioo (0 : ℝ) 1, p ≠ 1/2 → ∀ᶠ ρ in l, 1 ≤ limitRatio ρ p) :
    Tendsto limitFraction l (𝓝 1) := by
  have he := arc_dct id (fun _ ↦ π/2) (fun p hp hn ↦
    tendsto_const_nhds.congr' ((h p hp hn).mono fun ρ hρ ↦ by simp [min_eq_left hρ]))
  rw [intervalIntegral.integral_const] at he
  norm_num [smul_eq_mul, ← mul_div_assoc, pi_ne_zero] at he
  exact he

/-- The right-hand limit at zero is full area. -/
theorem tendsto_limitFraction_zero : Tendsto limitFraction (𝓝[>] 0) (𝓝 1) :=
  tail_of_clip fun _ hp hn ↦ weak_clip hp hn

/-- At strong coupling the limiting good fraction tends to one. -/
theorem tendsto_limitFraction_atTop : Tendsto limitFraction atTop (𝓝 1) :=
  tail_of_clip fun _ hp _ ↦ strong_clip hp

/-- A positive parameter minimizes the limiting good fraction. -/
theorem exists_min_limitFraction : ∃ r ∈ Ioi (0 : ℝ), IsMinOn limitFraction (Ioi 0) r := by
  by_cases h : ∀ t : ℝ, 0 < t → 1 ≤ limitFraction t
  · have h₁ : limitFraction 1 ≤ 1 := by
      rw [← one_pow 2, limitFraction_eq_area one_pos, one_pow]
      exact div_le_one_of_le₀ (measureReal_mono (subset_univ _)) measureReal_nonneg
    exact ⟨1, mem_Ioi.mpr one_pos, isMinOn_iff.mpr fun x hx ↦ h₁.trans (h x hx)⟩
  push Not at h
  obtain ⟨t, ht, hv⟩ := h
  obtain ⟨a,ha,ha'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (tendsto_limitFraction_zero.eventually (eventually_gt_nhds hv))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_limitFraction_atTop.eventually (eventually_gt_nhds hv))
  have hK : t ∈ Icc (min a t) (max b t) := ⟨min_le_right ..,le_max_right ..⟩
  have hs : Icc (min a t) (max b t) ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (lt_min ha ht) hx.1
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn ⟨t,hK⟩ (continuousOn_limitFraction.mono hs)
  refine ⟨r,hs hr,isMinOn_iff.mpr fun x hx ↦ ?_⟩
  by_cases H : x ∈ Icc (min a t) (max b t)
  · exact hm H
  · apply (hm hK).trans
    by_cases hxa : x < min a t
    · exact (ha' ⟨hx,lt_of_lt_of_le hxa (min_le_left ..)⟩).le
    · exact (hb x (le_trans (le_max_left ..) (le_of_not_ge fun hxb ↦ H ⟨le_of_not_gt hxa,hxb⟩))).le

end PetzPinching
