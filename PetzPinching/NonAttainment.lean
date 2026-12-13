import PetzPinching.Sharp

/-! # The sharp constant is not attained

`zero_phase_log_margin` gives the quantitative slack gain at phase cosine zero.
For a non-diagonal faithful reference the matched boundary estimate is strict
(`limitSlack_zero_lt_latitudeSlack`, by strict Bernoulli in `bprime_strict`). Concavity of the matched
difference makes the comparison strict for phase cosines `-1 < z ≤ 0` in the real nonnegative
gauge on each interior latitude satisfying the antipodal comparison. On the latitudes
where the limiting cutoff is below one, the physical threshold therefore lies strictly below the
limiting one (`phaseThreshold_lt_limitThreshold`). Such latitudes fill an interval next to the light
pole (`exists_limitRatio_lt_one`), so the area comparison is strict.
The area theorem `limitFraction_lt_goodFraction` gives the strict inequality in the real gauge.
See `CouplingLaw` for the result at every positive intrinsic coupling.
-/

noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ComplexOrder
namespace PetzPinching

/-- Strict form of `bprime` for `α ≠ 0` on an interior latitude, by strict Bernoulli. -/
theorem bprime_strict {p α Q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : α ≠ 0) (hQ : 0 ≤ Q) :
    0 < log ((p * (p + α ^ 2 * (1 - p)) / (1 + α ^ 2) + Q) / (p ^ 2 + Q)) +
      p * log (1 + α ^ 2) := by
  have hq0 : 0 < 1 - p := by linarith
  have ha2 : 0 < α ^ 2 := by positivity
  have hA : 0 < 1 + α ^ 2 := by positivity
  have hpos : 0 < p ^ 2 + Q := by positivity
  have hnum : 0 < p * (p + α ^ 2 * (1 - p)) / (1 + α ^ 2) + Q := by positivity
  have hbern : (1 + α ^ 2) ^ (1 - p) < 1 + (1 - p) * α ^ 2 :=
    rpow_one_add_lt_one_add_mul_self (by linarith) ha2.ne' hq0 (by linarith)
  have hAq : 0 < (1 + α ^ 2) ^ (1 - p) := Real.rpow_pos_of_pos hA _
  have hAp : (1 + α ^ 2) ^ p = (1 + α ^ 2) / (1 + α ^ 2) ^ (1 - p) := by
    rw [Real.rpow_sub hA, Real.rpow_one, div_div_cancel₀ hA.ne']
  have hmain : p ^ 2 + Q <
      (p * (p + α ^ 2 * (1 - p)) / (1 + α ^ 2) + Q) * (1 + α ^ 2) ^ p := by
    rw [hAp]
    have h1 : (p * (p + α ^ 2 * (1 - p)) / (1 + α ^ 2) + Q) *
        ((1 + α ^ 2) / (1 + α ^ 2) ^ (1 - p)) =
        (p * (p + α ^ 2 * (1 - p)) + Q * (1 + α ^ 2)) / (1 + α ^ 2) ^ (1 - p) := by
      field_simp
    rw [h1, lt_div_iff₀ hAq]
    have h2 := mul_lt_mul_of_pos_left hbern hpos
    have h3 : p * (p + α ^ 2 * (1 - p)) + Q * (1 + α ^ 2) - (p ^ 2 + Q) * (1 + (1 - p) * α ^ 2) =
        α ^ 2 * p * ((1 - p) ^ 2 + Q) := by ring
    have h4 : 0 ≤ α ^ 2 * p * ((1 - p) ^ 2 + Q) := by positivity
    linarith
  rw [← Real.log_rpow hA p, ← Real.log_mul (div_pos hnum hpos).ne' (Real.rpow_pos_of_pos hA p).ne']
  apply Real.log_pos
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpos, one_mul]
  exact hmain

/-- **Strict matched boundary estimate.** For a non-diagonal faithful reference in the real gauge,
the slack at phase cosine zero strictly exceeds the limiting slack on every interior latitude. -/
theorem limitSlack_zero_lt_latitudeSlack (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hne : B.m 0 1 ≠ 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    limitSlack (matchedSigma B) p 0 < latitudeSlack B p 0 := by
  obtain ⟨a, b, c, hs, ha, hb, hc, -, h0, h1, hσeq⟩ := sqrt_data B hB hg
  obtain ⟨g0, g1, -⟩ := log_sqrt_gaps_nonneg B hB hs hc
  have hc0 : c ≠ 0 := by
    intro h
    apply sqrt_nondiagonal B hne
    rw [hs]
    simp [sym, h]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hV : 0 ≤ (1 - p) * ((c / b) ^ 2 * p + (1 - p)) / (1 + (c / b) ^ 2) := by
    have := hp.1
    positivity
  have hstrict := bprime_strict hp.1 hp.2 (div_ne_zero hc0 ha.ne') hV
  rw [hσeq, latitudeSlack_eq_limitSlack_add B hB hs hp 0, overlap_eq B hs ha hb h0 h1 hp.1.le 0]
  simp only [mul_zero, add_zero]
  have hY : 0 < p ^ 2 + (1 - p) * ((c / b) ^ 2 * p + (1 - p)) / (1 + (c / b) ^ 2) := by
    have := hp.1
    positivity
  have hX : 0 < p * (p + (c / a) ^ 2 * (1 - p)) / (1 + (c / a) ^ 2) +
      (1 - p) * ((c / b) ^ 2 * p + (1 - p)) / (1 + (c / b) ^ 2) := by
    have := hp.1
    positivity
  rw [Real.log_div hX.ne' hY.ne'] at hstrict
  have t0 : 0 ≤ 2 * p * (log a - (B.M.sqrt.log.mat 0 0).re) := by
    have := hp.1
    positivity
  have t1 : 0 ≤ 2 * (1 - p) * (log b - (B.M.sqrt.log.mat 1 1).re) := by positivity
  linarith

/-- At phase cosine zero, the logarithmic margin holds without ordering the diagonals. -/
theorem zero_phase_log_margin (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let a := (B.M.sqrt.mat 0 1).re / (B.M.sqrt.mat 0 0).re
    log (1 + (1 - p) * a ^ 2) - (1 - p) * log (1 + a ^ 2) ≤
      latitudeSlack B p 0 - limitSlack (matchedSigma B) p 0 := by
  let u := (B.M.sqrt.mat 0 0).re
  let v := (B.M.sqrt.mat 1 1).re
  let c := (B.M.sqrt.mat 0 1).re
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hs : B.M.sqrt.mat = sym u v c := eq_sym _ hc.2.symm
  obtain ⟨hu, hv, h₀, h₁⟩ := sqrt_sq_entries B hB hs
  obtain ⟨g₀, g₁, -⟩ := log_sqrt_gaps_nonneg B hB hs hc.1
  have hp₀ := hp.1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  let a := c / u
  let V := (1 - p) * ((c / v) ^ 2 * p + (1 - p)) / (1 + (c / v) ^ 2)
  have hV : 0 ≤ V := by unfold V; positivity
  let X := p * (p + a ^ 2 * (1 - p)) / (1 + a ^ 2) + V
  let Y := p ^ 2 + V
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hC : 0 < 1 + a ^ 2 := by positivity
  have hW : 0 < 1 + (1 - p) * a ^ 2 := by positivity
  have hprod : (1 + (1 - p) * a ^ 2) * Y ≤ (1 + a ^ 2) * X := by
    apply sub_nonneg.mp
    calc
      _ = a ^ 2 * p * ((1 - p) ^ 2 + V) := by
        unfold X Y
        field_simp
        ring
      _ ≥ 0 := by positivity
  have hl := Real.log_le_log (mul_pos hW hY) hprod
  rw [Real.log_mul hW.ne' hY.ne', Real.log_mul hC.ne' hX.ne'] at hl
  have t₀ := mul_nonneg (show 0 ≤ 2 * p by positivity) g₀
  have t₁ := mul_nonneg (show 0 ≤ 2 * (1 - p) by positivity) g₁
  rw [show matchedSigma B = c / v from rfl, latitudeSlack_eq_limitSlack_add B hB hs hp,
    overlap_eq B hs hu hv h₀ h₁ hp₀.le]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  dsimp only [X, Y, V, a, c, u, v] at hl t₀ t₁ ⊢
  linarith only [hl, t₀, t₁]

/-- **Strict threshold shift.** On an interior latitude where the antipodal comparison holds and
the limiting cutoff is below one, a non-diagonal reference has a strictly lower phase
threshold than the limiting one. -/
theorem phaseThreshold_lt_limitThreshold (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hne : B.m 0 1 ≠ 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : limitSlack (matchedSigma B) p (-1) ≤ latitudeSlack B p (-1))
    (hm : limitRatio (matchedSigma B ^ 2) p < 1) :
    phaseThreshold B p < limitThreshold (matchedSigma B ^ 2) p := by
  set σ := matchedSigma B
  set m := limitRatio (σ ^ 2) p
  have hm0 : 0 ≤ m := limitRatio_nonneg (Ioo_subset_Icc_self hp) (sq_nonneg σ)
  have ht : limitThreshold (σ ^ 2) p = -m := by rw [limitThreshold, min_eq_right hm.le]
  -- strict propagation of the matched difference from `t = 0` to `t = m < 1`
  have hconc := matchedDifference_concave B hB hg hp
  have h0 := limitSlack_zero_lt_latitudeSlack B hB hg hne hp
  have hΦ := hconc.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    (show 0 ≤ 1 - m by linarith) hm0 (by ring : (1 - m) + m = 1)
  simp only [smul_eq_mul, neg_zero, mul_one, mul_zero, zero_add] at hΦ
  have hpos : limitSlack σ p (-m) < latitudeSlack B p (-m) := by
    have : 0 < (1 - m) * (latitudeSlack B p 0 - limitSlack σ p 0) +
        m * (latitudeSlack B p (-1) - limitSlack σ p (-1)) := by
      have h1 : 0 < (1 - m) * (latitudeSlack B p 0 - limitSlack σ p 0) :=
        mul_pos (by linarith) (by linarith)
      have h2 : 0 ≤ m * (latitudeSlack B p (-1) - limitSlack σ p (-1)) := mul_nonneg hm0 (by linarith)
      linarith
    linarith
  have hσ : 0 ≤ σ := matchedSigma_nonneg B hB hg
  have hs0 : 0 ≤ limitSlack σ p (-m) := by
    have := limitSlack_limitThreshold_nonneg hp hσ
    rwa [ht] at this
  have hGpos : 0 < latitudeSlack B p (-m) := by linarith
  -- continuity of the slack in the phase cosine moves the threshold strictly below `-m`
  have hq (T : QubitObservable) : Continuous (quadratic T p) := by
    unfold quadratic
    fun_prop
  have hR : 0 < quadratic (recoveryAt B p) p (-m) :=
    recovery_quadratic_pos B hB hg hp ⟨by linarith, by linarith⟩
  have hc : ContinuousAt (latitudeSlack B p) (-m) := by
    change ContinuousAt (fun z ↦ log (quadratic (recoveryAt B p) p z) - quadratic B.M.log p z -
      ∑ i, probs p i * log (probs p i / weight B i)) (-m)
    exact (((hq _).continuousAt.log hR.ne').sub (hq _).continuousAt).sub continuousAt_const
  have hev : ∀ᶠ z in 𝓝[<] (-m), 0 < latitudeSlack B p z ∧ -1 < z := by
    have e1 := hc.eventually (lt_mem_nhds hGpos)
    have e2 : ∀ᶠ z in 𝓝 (-m), -1 < z := lt_mem_nhds (by linarith)
    exact nhdsWithin_le_nhds (e1.and e2)
  obtain ⟨z, ⟨hGz, hz1⟩, hzm⟩ := (hev.and self_mem_nhdsWithin).exists
  rw [ht]
  calc phaseThreshold B p ≤ z :=
        csInf_le ⟨-1, fun _ hw ↦ hw.1.1⟩ ⟨⟨hz1.le, by linarith [show z < -m from hzm]⟩, hGz.le⟩
    _ < -m := hzm

/-- Near the light pole the limiting cutoff is small:
`m_ρ(p) ≤ 3 √p (ρ - log p) / (2 √ρ)` for `0 < p ≤ 1/2`. -/
theorem limitRatio_le_small {ρ p : ℝ} (hρ : 0 < ρ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    limitRatio ρ p ≤ 3 / (2 * √ρ) * (ρ * √p - log p * √p) := by
  have hq : 1 / 2 ≤ 1 - p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hlog : log p < 0 := Real.log_neg hp0 (by linarith)
  have hsr : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hsp : 0 < √p := Real.sqrt_pos.mpr hp0
  have hsq : 2 / 3 ≤ √(1 - p) := Real.le_sqrt_of_sq_le (by nlinarith)
  -- `E ≥ (1 + p log p) q`
  have hE : (1 + p * log p) * (1 - p) ≤ (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p)) := by
    have h1 : 1 ≤ (1 + ρ) ^ p := Real.one_le_rpow (by linarith) hp0.le
    have h2 : 1 + p * log p ≤ p ^ p := by
      rw [Real.rpow_def_of_pos hp0]
      linarith [Real.add_one_le_exp (log p * p)]
    have h3 : 1 - p ≤ (1 - p) ^ (1 - p) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (show 1 - p ≤ 1 by linarith)
    have h4 : 0 ≤ p ^ p * (1 - p) ^ (1 - p) := by positivity
    calc (1 + p * log p) * (1 - p) ≤ p ^ p * (1 - p) ^ (1 - p) :=
          mul_le_mul h2 h3 hq0.le (by positivity)
      _ ≤ (1 + ρ) ^ p * (p ^ p * (1 - p) ^ (1 - p)) := le_mul_of_one_le_left h4 h1
  have hN : limitNumerator ρ p ≤ p * (ρ - log p) := by
    unfold limitNumerator
    nlinarith
  have hD : 0 < 2 * √ρ * (1 - p) * √(p * (1 - p)) := by
    have := Real.sqrt_pos.mpr (mul_pos hp0 hq0)
    positivity
  rw [limitRatio, div_le_iff₀ hD, Real.sqrt_mul hp0.le]
  have e : 3 / (2 * √ρ) * (ρ * √p - log p * √p) * (2 * √ρ * (1 - p) * (√p * √(1 - p))) =
      3 * (ρ - log p) * (1 - p) * √(1 - p) * (√p * √p) := by
    field_simp
  rw [e, Real.mul_self_sqrt hp0.le]
  have h5 : 1 ≤ 3 * (1 - p) * √(1 - p) := by nlinarith
  have h6 : 0 < p * (ρ - log p) := mul_pos hp0 (by linarith)
  nlinarith

/-- The limiting cutoff is below one on an interval of latitudes next to the light pole. -/
theorem exists_limitRatio_lt_one {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Ioo (0 : ℝ) ε, limitRatio ρ p < 1 := by
  have ht : Tendsto (fun p : ℝ ↦ 3 / (2 * √ρ) * (ρ * √p - log p * √p)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ log p * p ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    have h2 : Tendsto (fun p : ℝ ↦ √p) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h1' : Tendsto (fun p : ℝ ↦ log p * √p) (𝓝[>] 0) (𝓝 0) :=
      h1.congr fun p ↦ by rw [Real.sqrt_eq_rpow]
    simpa using ((h2.const_mul ρ).sub h1').const_mul (3 / (2 * √ρ))
  have e1 : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < 1 / 2 ∧
      3 / (2 * √ρ) * (ρ * √p - log p * √p) < 1 :=
    e1.and (ht.eventually (eventually_lt_nhds one_pos))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min u (1 / 2), ⟨lt_min hu (by norm_num), by linarith [min_le_right u (1 / 2)]⟩,
    fun p hp ↦ ?_⟩
  have hpu : p ∈ Ioo 0 u := ⟨hp.1, hp.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hp2, hlt⟩ := hsub hpu
  exact (limitRatio_le_small hρ hp.1 hp2.le).trans_lt hlt

/-- A non-diagonal faithful reference in the real gauge has a positive matched ratio. -/
theorem matchedSigma_pos (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hne : B.m 0 1 ≠ 0) : 0 < matchedSigma B := by
  obtain ⟨a, b, c, hs, -, hb, hc, -, -, -, hσeq⟩ := sqrt_data B hB hg
  have hc0 : c ≠ 0 := by
    intro h
    apply sqrt_nondiagonal B hne
    rw [hs]
    simp [sym, h]
  rw [hσeq]
  exact div_pos (lt_of_le_of_ne hc (Ne.symm hc0)) hb

/-- **Strict area step.** If the antipodal comparison holds on every interior latitude, a
non-diagonal faithful reference in the real gauge has good fraction strictly above
`limitFraction (σ²)`. -/
theorem limitFraction_lt_goodFraction (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hne : B.m 0 1 ≠ 0) (h : AntipodalComparison B) :
    limitFraction (matchedSigma B ^ 2) < goodFraction B hB := by
  set ρ := matchedSigma B ^ 2
  have hρ : 0 < ρ := pow_pos (matchedSigma_pos B hB hg hne) 2
  obtain ⟨ε, hε, hsmall⟩ := exists_limitRatio_lt_one hρ
  rw [limitFraction_eq_integral, goodFraction_eq_integral, realGauge_eq_self B hg]
  set f : ℝ → ℝ := fun p ↦ arccos (limitThreshold ρ p) / π
  set g : ℝ → ℝ := fun p ↦ arccos (phaseThreshold B p) / π
  have hf : IntervalIntegrable f volume 0 1 := intervalIntegrable_limit_arc ρ
  have hgI : IntervalIntegrable g volume 0 1 := by
    have := intervalIntegrable_good_arc B hB
    rwa [realGauge_eq_self B hg] at this
  have hle (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : f p ≤ g p := by
    apply div_le_div_of_nonneg_right (Real.arccos_le_arccos _) pi_pos.le
    rcases hp.1.eq_or_lt with rfl | h0
    · have : limitRatio ρ 0 = 0 := by simp [limitRatio]
      rw [limitThreshold, this, min_eq_right zero_le_one, neg_zero]
      exact (phaseThreshold_mem B hB hg hp).2
    rcases hp.2.eq_or_lt with rfl | h1
    · have : limitRatio ρ 1 = 0 := by simp [limitRatio]
      rw [limitThreshold, this, min_eq_right zero_le_one, neg_zero]
      exact (phaseThreshold_mem B hB hg hp).2
    exact phaseThreshold_le_limitThreshold B hB hg ⟨h0, h1⟩ (h p ⟨h0, h1⟩)
  have hlt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) ε) : f p < g p := by
    have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hε.2⟩
    have hthr := phaseThreshold_lt_limitThreshold B hB hg hne hp' (h p hp') (hsmall p hp)
    have hmem := phaseThreshold_mem B hB hg (Ioo_subset_Icc_self hp')
    have hlim := limitThreshold_mem (Ioo_subset_Icc_self hp') hρ.le
    exact div_lt_div_of_pos_right (Real.arccos_lt_arccos hmem.1 hthr (by linarith [hlim.2]))
      pi_pos
  have hd : IntervalIntegrable (fun p ↦ g p - f p) volume 0 1 := hgI.sub hf
  have hd1 : IntervalIntegrable (fun p ↦ g p - f p) volume 0 ε :=
    hd.mono_set (uIcc_subset_uIcc (by simp) (by rw [mem_uIcc]; left; exact ⟨hε.1.le, hε.2.le⟩))
  have hd2 : IntervalIntegrable (fun p ↦ g p - f p) volume ε 1 :=
    hd.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; left; exact ⟨hε.1.le, hε.2.le⟩) (by simp))
  have i1 : 0 < ∫ p in (0 : ℝ)..ε, (g p - f p) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hd1 (fun p hp ↦ sub_pos.mpr (hlt p hp)) hε.1
  have i2 : 0 ≤ ∫ p in ε..(1 : ℝ), (g p - f p) :=
    intervalIntegral.integral_nonneg hε.2.le fun p hp ↦
      sub_nonneg.mpr (hle p ⟨by linarith [hp.1, hε.1], hp.2⟩)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hd1 hd2
  rw [intervalIntegral.integral_sub hgI hf] at hsum
  linarith

end PetzPinching
