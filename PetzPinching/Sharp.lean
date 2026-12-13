import PetzPinching.LimitBoundCert

/-! # Basis exchange and auxiliary bounds

`goodFraction_swapState` gives invariance under exchange in the real nonnegative gauge.
`largeCouplingMargin` proves a separate estimate at four. For the exact results at all
positive couplings see `CouplingLaw` and `SharpResults`.
-/

noncomputable section
open Set Real MeasureTheory
open scoped ComplexOrder Matrix
namespace PetzPinching

/-- The permutation matrix exchanging the two computational basis vectors. -/
def swapMat : Matrix Qubit Qubit ℂ := !![0, 1; 1, 0]

theorem swapMat_mem : swapMat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]

/-- The basis exchange as a unitary. -/
def swapUnitary : Matrix.unitaryGroup Qubit ℂ := ⟨swapMat, swapMat_mem⟩

/-- The reference with the two computational basis vectors exchanged. -/
def swapState (B : QubitState) : QubitState where
  M := B.M.conj swapUnitary.val
  nonneg := HermitianMat.conj_nonneg _ B.nonneg
  tr := (HermitianMat.trace_conj_unitary B.M swapUnitary).trans B.tr

/-- Conjugating by the basis exchange permutes the entries. -/
theorem swap_entries (T : QubitObservable) :
    (T.conj swapUnitary.val).mat 0 0 = T.mat 1 1 ∧
    (T.conj swapUnitary.val).mat 0 1 = T.mat 1 0 ∧
    (T.conj swapUnitary.val).mat 1 0 = T.mat 0 1 ∧
    (T.conj swapUnitary.val).mat 1 1 = T.mat 0 0 := by
  simp only [HermitianMat.conj_apply_mat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [swapUnitary, swapMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct]

theorem weight_swapState (B : QubitState) :
    weight (swapState B) 0 = weight B 1 ∧ weight (swapState B) 1 = weight B 0 := by
  obtain ⟨h0, -, -, h1⟩ := swap_entries B.M
  exact ⟨congrArg Complex.re h0, congrArg Complex.re h1⟩

theorem swapState_posDef (B : QubitState) (hB : B.m.PosDef) : (swapState B).m.PosDef :=
  HermitianMat.conj_posDef hB Unitary.isUnit_coe

theorem swapState_sqrt (B : QubitState) : (swapState B).M.sqrt = B.M.sqrt.conj swapUnitary.val := by
  change (B.M.conj swapUnitary.val).sqrt = _
  rw [HermitianMat.sqrt, HermitianMat.cfc_conj_unitary]
  rfl

theorem swapState_log (B : QubitState) : (swapState B).M.log = B.M.log.conj swapUnitary.val :=
  HermitianMat.cfc_conj_unitary B.M Real.log swapUnitary

theorem quadratic_swap (T : QubitObservable) (p z : ℝ) :
    quadratic (T.conj swapUnitary.val) p z = quadratic T (1 - p) z := by
  obtain ⟨h0, h01, -, h1⟩ := swap_entries T
  have hc : (T.mat 1 0).re = (T.mat 0 1).re := by
    have e := T.H.apply 0 1
    rw [← e]
    simp
  simp only [quadratic, h0, h01, h1, hc, sub_sub_cancel]
  ring

theorem recoveryAt_swap (B : QubitState) (p : ℝ) :
    recoveryAt (swapState B) p = (recoveryAt B (1 - p)).conj swapUnitary.val := by
  obtain ⟨w0, w1⟩ := weight_swapState B
  have hd : HermitianMat.diagonal ℂ (fun i ↦ probs p i / weight (swapState B) i) =
      (HermitianMat.diagonal ℂ (fun i ↦ probs (1 - p) i / weight B i)).conj
        swapUnitary.valᴴ := by
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swapUnitary, swapMat, Matrix.diagonal, probs,
        w0, w1, Matrix.conjTranspose_apply]
  have hP : swapUnitary.valᴴ * swapUnitary.valᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, swapUnitary, swapMat, Matrix.conjTranspose_apply]
  unfold recoveryAt
  rw [swapState_sqrt, HermitianMat.conj_apply_mat, hd, HermitianMat.conj_conj,
    HermitianMat.conj_conj, Matrix.mul_assoc, hP, Matrix.mul_one]

/-- **Exchanging the basis reflects the latitudes.** -/
theorem latitudeSlack_swapState (B : QubitState) (p z : ℝ) : latitudeSlack (swapState B) p z = latitudeSlack B (1 - p) z := by
  obtain ⟨w0, w1⟩ := weight_swapState B
  unfold latitudeSlack
  rw [recoveryAt_swap, quadratic_swap, swapState_log, quadratic_swap]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one, w0, w1,
    sub_sub_cancel]
  ring

theorem phaseThreshold_swapState (B : QubitState) (p : ℝ) :
    phaseThreshold (swapState B) p = phaseThreshold B (1 - p) := by
  simp only [phaseThreshold, latitudeSlack_swapState]

theorem swapState_gauge (B : QubitState) (hg : 0 ≤ B.m 0 1) : 0 ≤ (swapState B).m 0 1 := by
  obtain ⟨-, h01, -, -⟩ := swap_entries B.M
  change 0 ≤ (B.M.conj swapUnitary.val).mat 0 1
  rw [h01, ← B.M.H.apply 1 0]
  have hr : B.m 0 1 = ((B.m 0 1).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hg).2.symm
  change 0 ≤ star (B.m 0 1)
  rw [hr, Complex.star_def, Complex.conj_ofReal, ← hr]
  exact hg

/-- The good fraction does not see the diagonal gauge. -/
theorem goodFraction_realGauge (B : QubitState) (hB : B.m.PosDef) :
    goodFraction (realGauge B) (realGauge_pos B hB) = goodFraction B hB := by
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  rw [goodFraction_eq_integral, goodFraction_eq_integral, realGauge_eq_self _ hg]

/-- **Basis exchange in the real nonnegative gauge.** For a faithful reference with `0 ≤ B.m 0 1`,
exchanging the two basis vectors preserves the good fraction. The reduction of a general faithful
reference by rephasing and ordering is `exists_ordered_gauge`. -/
theorem goodFraction_swapState (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) :
    goodFraction (swapState B) (swapState_posDef B hB) = goodFraction B hB := by
  rw [goodFraction_eq_integral, goodFraction_eq_integral, realGauge_eq_self _ hg,
    realGauge_eq_self _ (swapState_gauge B hg)]
  simp only [phaseThreshold_swapState]
  rw [intervalIntegral.integral_comp_sub_left
    (fun p ↦ arccos (phaseThreshold B p) / π) (1 : ℝ)]
  norm_num

/-- Every faithful reference has the good fraction of one in the real nonnegative gauge whose
first diagonal entry is the larger. -/
theorem exists_ordered_gauge (B : QubitState) (hB : B.m.PosDef) :
    ∃ C : QubitState, ∃ hC : C.m.PosDef, 0 ≤ C.m 0 1 ∧ weight C 1 ≤ weight C 0 ∧
      ‖C.m 0 1‖ = ‖B.m 0 1‖ ∧ goodFraction C hC = goodFraction B hB := by
  have hR := realGauge_pos B hB
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  have hn : ‖(realGauge B).m 0 1‖ = ‖B.m 0 1‖ := by
    rw [realGauge_entry, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rcases le_total (weight B 1) (weight B 0) with hd | hd
  · exact ⟨realGauge B, hR, hg, by rwa [weight_realGauge], hn, goodFraction_realGauge B hB⟩
  · refine ⟨swapState (realGauge B), swapState_posDef _ hR, swapState_gauge _ hg, ?_, ?_, ?_⟩
    · rw [(weight_swapState _).1, (weight_swapState _).2, weight_realGauge]
      exact hd
    · obtain ⟨-, h01, -, -⟩ := swap_entries (realGauge B).M
      change ‖((realGauge B).M.conj swapUnitary.val).mat 0 1‖ = _
      rw [h01, ← (realGauge B).M.H.apply 1 0]
      change ‖star ((realGauge B).m 0 1)‖ = _
      rw [norm_star, hn]
    · rw [goodFraction_swapState _ hR hg, goodFraction_realGauge]

/-- In the real gauge the square root is real symmetric with positive diagonal, nonnegative
coupling and positive determinant. -/
theorem sqrt_data (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) :
    ∃ a b c : ℝ, B.M.sqrt.mat = sym a b c ∧ 0 < a ∧ 0 < b ∧ 0 ≤ c ∧ c ^ 2 < a * b ∧
      a ^ 2 + c ^ 2 = weight B 0 ∧ b ^ 2 + c ^ 2 = weight B 1 ∧ matchedSigma B = c / b := by
  set a := (B.M.sqrt.mat 0 0).re
  set b := (B.M.sqrt.mat 1 1).re
  set c := (B.M.sqrt.mat 0 1).re
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hs : B.M.sqrt.mat = sym a b c := eq_sym B.M.sqrt hc.2.symm
  obtain ⟨ha, hb, h0, h1⟩ := sqrt_sq_entries B hB hs
  have hd := (HermitianMat.sqrt_posDef hB).det_pos
  rw [hs] at hd
  have hdet : 0 < a * b - c * c := by
    exact_mod_cast (show (0 : ℂ) < (a : ℂ) * b - (c : ℂ) * c by
      simpa [sym, Matrix.det_fin_two] using hd)
  exact ⟨a, b, c, hs, ha, hb, hc.1, by nlinarith, h0, h1, rfl⟩

/-- The two diagonal Jensen gaps and the off-diagonal entry of `log √B` are nonnegative. -/
theorem log_sqrt_gaps_nonneg (B : QubitState) (hB : B.m.PosDef) {a b c : ℝ}
    (hs : B.M.sqrt.mat = sym a b c) (hc : 0 ≤ c) :
    0 ≤ log a - (B.M.sqrt.log.mat 0 0).re ∧ 0 ≤ log b - (B.M.sqrt.log.mat 1 1).re ∧
      0 ≤ (B.M.sqrt.log.mat 0 1).re := by
  have hS := HermitianMat.sqrt_posDef hB
  have d0 := log_diagonal_le _ hS 0
  have d1 := log_diagonal_le _ hS 1
  rw [hs] at d0 d1
  simp only [sym, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_re] at d0 d1
  obtain ⟨ν, β, hν, -, hK⟩ := cfc_affine_interp B.M.sqrt Real.log
    (fun i j h ↦ Real.log_le_log (hS.eigenvalues_pos i) h)
  obtain ⟨-, -, k01⟩ := affine_entries B.M.sqrt ν β
  rw [← hK] at k01
  change (B.M.sqrt.log.mat 0 1).re = _ at k01
  have e01 : (B.M.sqrt.mat 0 1).re = c := by rw [hs]; simp [sym]
  rw [e01] at k01
  exact ⟨by linarith, by linarith, by rw [k01]; positivity⟩

/-- The overlap ratio at the antipodal phase on a latitude `p ≥ 1/2`, for `0 ≤ α ≤ 1/σ < 1`. -/
private theorem overlap_ratio_large {p α σ : ℝ} (hp : p ∈ Ico (1 / 2 : ℝ) 1) (hσ : 1 < σ)
    (hα0 : 0 ≤ α) (hασ : α ≤ 1 / σ) :
    2 * log (1 - 1 / σ) - log (1 + 1 / σ ^ 2) ≤
      log (p * (p + α ^ 2 * (1 - p) + 2 * α * (√p * √(1 - p)) * -1) / (1 + α ^ 2) +
          (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * (√p * √(1 - p)) * -1) / (1 + σ ^ 2)) -
        log (p ^ 2 +
          (1 - p) * (σ ^ 2 * p + (1 - p) + 2 * σ * (√p * √(1 - p)) * -1) / (1 + σ ^ 2)) := by
  have p0 : 0 < p := by linarith [hp.1]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hσ0 : 0 < σ := by linarith
  have hsp := Real.sq_sqrt p0.le
  have hsq := Real.sq_sqrt hq.le
  have hsq_le : √(1 - p) ≤ √p := Real.sqrt_le_sqrt (by linarith [hp.1])
  have hsp0 := Real.sqrt_nonneg p
  have hsq0 := Real.sqrt_nonneg (1 - p)
  have eV : σ ^ 2 * p + (1 - p) + 2 * σ * (√p * √(1 - p)) * -1 = (σ * √p - √(1 - p)) ^ 2 := by
    linear_combination -σ ^ 2 * hsp - hsq
  have eU : p + α ^ 2 * (1 - p) + 2 * α * (√p * √(1 - p)) * -1 = (√p - α * √(1 - p)) ^ 2 := by
    linear_combination -hsp - α ^ 2 * hsq
  rw [eV, eU]
  set V := (1 - p) * (σ * √p - √(1 - p)) ^ 2 / (1 + σ ^ 2)
  set U := p * (√p - α * √(1 - p)) ^ 2 / (1 + α ^ 2)
  have hV : 0 ≤ V := by positivity
  have hk1 : 0 < 1 - 1 / σ := by
    rw [sub_pos, div_lt_one hσ0]
    exact hσ
  have hiσ : 0 < 1 / σ := one_div_pos.mpr hσ0
  set κ := (1 - 1 / σ) ^ 2 / (1 + 1 / σ ^ 2)
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have e1 : (1 - 1 / σ) ^ 2 = 1 - 2 * (1 / σ) + (1 / σ) ^ 2 := by ring
    have e2 : 1 / σ ^ 2 = (1 / σ) ^ 2 := by ring
    rw [e1, e2]
    linarith
  have hU : κ * p ^ 2 ≤ U := by
    have hlin : √p * (1 - 1 / σ) ≤ √p - α * √(1 - p) := by
      have : α * √(1 - p) ≤ 1 / σ * √p := mul_le_mul hασ hsq_le hsq0 hiσ.le
      linarith
    have hsq2 : p * (1 - 1 / σ) ^ 2 ≤ (√p - α * √(1 - p)) ^ 2 := by
      calc p * (1 - 1 / σ) ^ 2 = (√p * (1 - 1 / σ)) ^ 2 := by rw [mul_pow, hsp]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hlin 2
    have hden : 1 + α ^ 2 ≤ 1 + 1 / σ ^ 2 := by
      have := pow_le_pow_left₀ hα0 hασ 2
      have e2 : 1 / σ ^ 2 = (1 / σ) ^ 2 := by ring
      linarith
    simp only [U, κ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsq2 (show 0 ≤ p * (1 + α ^ 2) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ p * (p * (1 - 1 / σ) ^ 2) by positivity)
    nlinarith
  have hY : 0 < p ^ 2 + V := by positivity
  have hX : κ * (p ^ 2 + V) ≤ U + V := by nlinarith
  have hlog : log κ + log (p ^ 2 + V) ≤ log (U + V) := by
    rw [← Real.log_mul hκ0.ne' hY.ne']
    exact Real.log_le_log (by positivity) hX
  have hκlog : log κ = 2 * log (1 - 1 / σ) - log (1 + 1 / σ ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  linarith

/-- **Large-coupling estimate.** In the real gauge with matched ratio `σ > 1`,
on every latitude `1/2 ≤ p < 1` the antipodal slack is at least
`Γ(σ, p) = s_{σ²}(p, -1) + 2 log (1 - 1/σ) - log (1 + 1/σ²)`. -/
theorem latitudeSlack_neg_one_ge_large (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Ico (1 / 2 : ℝ) 1)
    (hσ : 1 < matchedSigma B) :
    limitSlack (matchedSigma B) p (-1) + 2 * log (1 - 1 / matchedSigma B) -
      log (1 + 1 / matchedSigma B ^ 2) ≤ latitudeSlack B p (-1) := by
  obtain ⟨a, b, c, hs, ha, hb, hc, hdet, h0, h1, hσeq⟩ := sqrt_data B hB hg
  obtain ⟨g0, g1, g01⟩ := log_sqrt_gaps_nonneg B hB hs hc
  rw [hσeq] at hσ ⊢
  have p0 : 0 < p := by linarith [hp.1]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hσ0 : 0 < c / b := by linarith
  have hα0 : 0 ≤ c / a := div_nonneg hc ha.le
  have hασ : c / a ≤ 1 / (c / b) := by
    rw [le_div_iff₀ hσ0, div_mul_div_comm, div_le_one (mul_pos ha hb)]
    nlinarith
  have hratio := overlap_ratio_large hp hσ hα0 hασ
  rw [latitudeSlack_eq_limitSlack_add B hB hs ⟨p0, hp.2⟩ (-1), overlap_eq B hs ha hb h0 h1 p0.le (-1),
    Real.sqrt_mul p0.le]
  have hpα : 0 ≤ p * log (1 + (c / a) ^ 2) :=
    mul_nonneg p0.le (Real.log_nonneg (by nlinarith [sq_nonneg (c / a)]))
  have t0 : 0 ≤ 2 * p * (log a - (B.M.sqrt.log.mat 0 0).re) := by positivity
  have t1 : 0 ≤ 2 * (1 - p) * (log b - (B.M.sqrt.log.mat 1 1).re) := by positivity
  have t2 : 0 ≤ 4 * √p * √(1 - p) * (B.M.sqrt.log.mat 0 1).re := by positivity
  linarith

/-- The antipodal limiting slack in the form `H(p) + log D(τ) - p log (1 + τ²)`. -/
private theorem limitSlack_neg_one_eq {p τ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hτ : 0 ≤ τ) :
    limitSlack τ p (-1) = -(p * log p + (1 - p) * log (1 - p)) +
      (log (p ^ 2 + (1 - p) ^ 2 + τ ^ 2 * p - 2 * τ * (1 - p) * √(p * (1 - p))) -
        p * log (1 + τ ^ 2)) := by
  have h1 : 0 < 1 + τ ^ 2 := by positivity
  have hY := limit_overlap_pos hp hτ (le_refl (-1 : ℝ))
  have e : p ^ 2 + (1 - p) * (τ ^ 2 * p + (1 - p) + 2 * τ * √(p * (1 - p)) * -1) / (1 + τ ^ 2) =
      (p ^ 2 + (1 - p) ^ 2 + τ ^ 2 * p - 2 * τ * (1 - p) * √(p * (1 - p))) / (1 + τ ^ 2) := by
    field_simp
    ring
  have hD : 0 < p ^ 2 + (1 - p) ^ 2 + τ ^ 2 * p - 2 * τ * (1 - p) * √(p * (1 - p)) := by
    rw [e] at hY
    exact (div_pos_iff_of_pos_right h1).mp hY
  rw [limitSlack_eq, e, Real.log_div hD.ne' h1.ne']
  ring

/-- On latitudes `p ≥ 1/2` the antipodal limiting slack increases with `σ ≥ 4`. -/
theorem limitSlack_neg_one_mono {p σ : ℝ} (hp : p ∈ Ico (1 / 2 : ℝ) 1) (hσ : 4 ≤ σ) :
    limitSlack 4 p (-1) ≤ limitSlack σ p (-1) := by
  have p0 : 0 < p := by linarith [hp.1]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  set r := √(p * (1 - p))
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = p * (1 - p) := Real.sq_sqrt (by positivity)
  have hr : r ≤ 1 / 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  let D : ℝ → ℝ := fun τ ↦ p ^ 2 + (1 - p) ^ 2 + τ ^ 2 * p - 2 * τ * (1 - p) * r
  let g : ℝ → ℝ := fun τ ↦ log (D τ) - p * log (1 + τ ^ 2)
  have hDpos (τ : ℝ) (hτ : 0 ≤ τ) : 0 < D τ := by
    have h1 : 0 < 1 + τ ^ 2 := by positivity
    have hY := limit_overlap_pos ⟨p0, hp.2⟩ hτ (le_refl (-1 : ℝ))
    have e : p ^ 2 + (1 - p) * (τ ^ 2 * p + (1 - p) + 2 * τ * r * -1) / (1 + τ ^ 2) =
        D τ / (1 + τ ^ 2) := by
      simp only [D]
      field_simp
      ring
    rw [e] at hY
    exact (div_pos_iff_of_pos_right h1).mp hY
  have hderiv (τ : ℝ) (hτ : 0 ≤ τ) : HasDerivAt g
      ((2 * τ * p - 2 * (1 - p) * r) / D τ - p * (2 * τ / (1 + τ ^ 2))) τ := by
    have hD : HasDerivAt D (2 * τ * p - 2 * (1 - p) * r) τ := by
      have h := (((hasDerivAt_pow 2 τ).mul_const p).sub
        ((hasDerivAt_id' τ).mul_const (2 * (1 - p) * r))).const_add (p ^ 2 + (1 - p) ^ 2)
      convert h using 1
      · funext x
        simp only [D, Pi.sub_apply]
        ring
      · norm_num
    have hE : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * τ) τ := by
      simpa using (hasDerivAt_pow 2 τ).const_add 1
    exact (hD.log (hDpos τ hτ).ne').sub ((hE.log (by positivity)).const_mul p)
  have hmono : MonotoneOn g (Ici 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 4)
      (fun τ hτ ↦ (hderiv τ (by linarith [mem_Ici.mp hτ])).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (by linarith [mem_Ici.mp (interior_subset hτ)])).differentiableAt
        |>.differentiableWithinAt)
    intro τ hτ
    rw [interior_Ici] at hτ
    have hτ4 : 4 < τ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    rw [(hderiv τ hτ0).deriv]
    have hDτ := hDpos τ hτ0
    have h1 : 0 < 1 + τ ^ 2 := by positivity
    rw [sub_nonneg, mul_div_assoc', div_le_div_iff₀ h1 hDτ]
    have key : 0 ≤ 2 * τ * p ^ 2 + τ ^ 3 * p - r + τ ^ 2 * r * (2 * p - 1) := by
      have h64 : (4 : ℝ) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (by norm_num) hτ4.le 3
      have h3 : 32 ≤ τ ^ 3 * p := by
        calc (32 : ℝ) = 4 ^ 3 * (1 / 2) := by norm_num
          _ ≤ τ ^ 3 * p := mul_le_mul h64 hp.1 (by norm_num) (by positivity)
      have h4 : 0 ≤ τ ^ 2 * r * (2 * p - 1) := by
        have : 0 ≤ 2 * p - 1 := by linarith [hp.1]
        positivity
      nlinarith
    have e : (2 * τ * p - 2 * (1 - p) * r) * (1 + τ ^ 2) - p * (2 * τ) * D τ =
        2 * (1 - p) * (2 * τ * p ^ 2 + τ ^ 3 * p - r + τ ^ 2 * r * (2 * p - 1)) := by
      simp only [D]
      ring
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 - p)) key
    linarith
  rw [limitSlack_neg_one_eq ⟨p0, hp.2⟩ (by norm_num),
    limitSlack_neg_one_eq ⟨p0, hp.2⟩ (by linarith)]
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσ) hσ
  simp only [g, D] at this
  linarith

/-- Nonnegativity of the large-coupling margin on `[1/2, 19/25]`, proved analytically by
`largeCouplingMargin`. -/
def LargeCouplingMargin : Prop :=
  ∀ p ∈ Icc (1 / 2 : ℝ) (19 / 25),
    0 ≤ limitSlack 4 p (-1) + 2 * log (1 - 1 / 4) - log (1 + 1 / 4 ^ 2)

private theorem cap_chord {p : ℝ} (hp : p ∈ Icc (1/2 : ℝ) (19/25)) :
    p * log 17 ≤ log (27/34 * (20*p - 7/2)) := by
  have endpoint (n d : ℕ) (z : ℝ) (h : (17 : ℝ)^n ≤ z^d) (hz : 0 < z) :
      (n : ℝ)*log 17 ≤ d * log z := by
    simpa only [log_pow] using log_le_log (by positivity) h
  have hlo := endpoint 1 2 (351/68) (by norm_num) (by norm_num)
  have hhi := endpoint 19 25 (3159/340) (by norm_num) (by norm_num)
  obtain ⟨t, ht, ht', he⟩ := exists_bary (by norm_num) hp
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (3159/340 : ℝ) ∈ Ioi 0 by norm_num) (show (351/68 : ℝ) ∈ Ioi 0 by norm_num)
    ht (sub_nonneg.mpr ht') (by ring : t + (1-t) = 1)
  simp only [smul_eq_mul] at hc
  rw [show 27/34*(20*p-7/2) = t*(3159/340)+(1-t)*(351/68) by rw [he]; ring]
  apply le_trans _ hc
  rw [he, add_mul, mul_assoc, mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left _ ht) (mul_le_mul_of_nonneg_left _ (by linarith))
  · norm_num at hhi
    linarith
  · norm_num at hlo
    linarith

/-- Concavity of log and two rational endpoint comparisons prove the large-coupling margin. -/
theorem largeCouplingMargin : LargeCouplingMargin := by
  intro p hp
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hq : 0 < 1-p := sub_pos.mpr hp'.2
  have hpp := hp'.1
  have hE := strictConcaveOn_log_Ioi.concaveOn.2 hp'.1 hq hp'.1.le hq.le
    (by ring : p + (1-p) = 1)
  simp only [smul_eq_mul] at hE
  have hQ : p*p+(1-p)*(1-p) ≤ 2/3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2), hp.2]
  have hH := hE.trans (log_le_log (by positivity) hQ)
  have hr : √(p*(1-p)) ≤ 1/2 := by
    nlinarith [sq_sqrt (mul_nonneg hpp.le hq.le), sq_nonneg (p-1/2)]
  have hbase : 0 < 20*p-7/2 := by linarith [hp.1]
  have hD := log_le_log hbase (show 20*p-7/2 ≤
      p^2+(1-p)^2+4^2*p-2*4*(1-p)*√(p*(1-p)) by
    nlinarith [sq_nonneg (p-1/2), mul_le_mul_of_nonneg_left hr hq.le])
  have hc := cap_chord hp
  rw [log_mul (by norm_num) hbase.ne'] at hc
  have he : log (27/34 : ℝ) + log (2/3) =
      2*log (1-1/4) - log (1+1/4^2) := by
    have hpow := log_pow (1-1/4 : ℝ) 2
    norm_num only [Nat.cast_ofNat] at hpow ⊢
    rw [← log_mul (by norm_num) (by norm_num), ← hpow, ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [limitSlack_neg_one_eq hp' (by norm_num)]
  norm_num only [show (1+4^2 : ℝ) = 17 by norm_num]
  linarith only [hc, hH, hD, he]

/-! ### Assembly -/

theorem limitFraction_ge_half {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 / 2 ≤ limitFraction ρ := by
  have h : 0 ≤ ∫ p in (0 : ℝ)..1, arcsin (min 1 (limitRatio ρ p)) :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      arcsin_nonneg.mpr (le_min zero_le_one (limitRatio_nonneg hp hρ))
  unfold limitFraction
  have := mul_nonneg (inv_nonneg.mpr pi_pos.le) h
  linarith

theorem limitFraction_le_one (ρ : ℝ) : limitFraction ρ ≤ 1 := by
  have h := limitFraction_le_of_integral (integral_limit_arcsin_le_half (ρ := ρ) zero_le_one)
  norm_num at h
  linarith

theorem bddBelow_limitFraction :
    BddBelow (range fun ρ : Ioi (0 : ℝ) ↦ limitFraction ρ) :=
  ⟨1 / 2, by rintro _ ⟨ρ, rfl⟩; exact limitFraction_ge_half (le_of_lt ρ.2)⟩

/-- In the ordered real gauge, large coupling gives at least three quarters good area. -/
theorem goodFraction_ge_three_quarters_of_large_coupling (B : QubitState)
    (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) (hd : weight B 1 ≤ weight B 0)
    (hσ : 4 ≤ matchedSigma B) : 3 / 4 ≤ goodFraction B hB := by
  have hthr (p : ℝ) (hp : p ∈ Icc (1 / 2 : ℝ) 1) : phaseThreshold B p = -1 := by
    apply phaseThreshold_eq_neg_one B hB hg ⟨by linarith [hp.1], hp.2⟩
    rcases le_or_gt (19 / 25) p with h | h
    · exact latitudeSlack_cap_nonneg B hB hg hd ⟨h, hp.2⟩ ⟨le_rfl, by norm_num⟩
    · have hΓ := latitudeSlack_neg_one_ge_large B hB hg ⟨hp.1, by linarith⟩ (by linarith)
      have hm := limitSlack_neg_one_mono ⟨hp.1, by linarith⟩ hσ
      have hσ0 : 0 < matchedSigma B := by linarith
      have hl1 : log (1 - 1 / 4) ≤ log (1 - 1 / matchedSigma B) := by
        apply Real.log_le_log (by norm_num)
        have : 1 / matchedSigma B ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hσ
        linarith
      have hl2 : log (1 + 1 / matchedSigma B ^ 2) ≤ log (1 + 1 / 4 ^ 2) := by
        apply Real.log_le_log (by positivity)
        have : 1 / matchedSigma B ^ 2 ≤ 1 / 4 ^ 2 :=
          one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hσ 2)
        linarith
      have := largeCouplingMargin p ⟨hp.1, h.le⟩
      linarith
  rw [goodFraction_eq_integral, realGauge_eq_self B hg]
  have hint := intervalIntegrable_good_arc B hB
  rw [realGauge_eq_self B hg] at hint
  have h1 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold B p) / π) volume 0 (1 / 2) :=
    hint.mono_set (uIcc_subset_uIcc (by simp) (by rw [mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold B p) / π) volume (1 / 2) 1 :=
    hint.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; norm_num) (by simp))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (intervalIntegrable_const (c := (1 / 2 : ℝ))) h1 (fun p hp ↦ by
      have ht := phaseThreshold_mem B hB hg ⟨hp.1, by linarith [hp.2]⟩
      have : π / 2 ≤ arccos (phaseThreshold B p) := by
        rw [← arccos_zero]
        exact arccos_le_arccos ht.2
      rw [le_div_iff₀ pi_pos]
      linarith)
  have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := (1 : ℝ))) h2 (fun p hp ↦ by
      rw [hthr p hp, arccos_neg_one, div_self pi_ne_zero])
  simp only [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
  linarith

end PetzPinching
