import PetzPinching.LimitArea
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Sharpness of the limiting good fraction

For `σ > 0` and `0 < ε < 1/2` with `σ² ε < 1/2`, let `S_ε` be the real symmetric matrix with rows
`(1, σε)` and `(σε, ε)`, and `B_ε = S_ε² / tr (S_ε²)` (`familyState`). Its square root is
`S_ε / √(tr S_ε²)`, so its matched ratio `S₀₁ / S₁₁` is exactly `σ` and `α = S₀₁ / S₀₀ = σε`.
The sequence uses `ε = familyParam σ n`. As `ε → 0` the
reference tends to the projector on `e₀`.

Main results:

* `sqrt_mat_eq`: the Cayley–Hamilton form `√B = (B + δ I) / √(1 + 2δ)`, `δ = √(det B)`, of the
  square root of a faithful reference in the real nonnegative gauge.
* `log_entries_le`: explicit bounds on the entries of the logarithm of a positive real symmetric
  qubit matrix.
* `latitudeSlack_eq_limitSlack_add`: in the real gauge on an interior latitude, the slack is the limiting slack plus an overlap ratio, `p log (1 + α²)`,
  two diagonal Jensen gaps of `log √B` and its off-diagonal entry.
* `tendsto_latitudeSlack_family`: along `B_ε` the slack converges pointwise to the limiting slack.
* `tendsto_phaseThreshold_family`: on every interior latitude the phase thresholds converge to
  the limiting threshold.
* `tendsto_goodFraction_family`: by dominated convergence the good fractions converge to
  `limitFraction (σ²)`.
* `sharpConstant_le_limitFraction`: the infimum `sharpConstant` of the good fraction over faithful
  references is at most `limitFraction ρ` for every `ρ > 0`.
-/

noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ComplexOrder
namespace PetzPinching

/-- **Cayley–Hamilton form of the square root.** In the real nonnegative gauge,
`√B = (B + δ I) / √(1 + 2δ)` with `δ = √(det B)`. -/
theorem sqrt_mat_eq (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) :
    B.M.sqrt.mat = sym
      ((weight B 0 + √(weight B 0 * weight B 1 - (B.m 0 1).re ^ 2)) /
        √(1 + 2 * √(weight B 0 * weight B 1 - (B.m 0 1).re ^ 2)))
      ((weight B 1 + √(weight B 0 * weight B 1 - (B.m 0 1).re ^ 2)) /
        √(1 + 2 * √(weight B 0 * weight B 1 - (B.m 0 1).re ^ 2)))
      ((B.m 0 1).re / √(1 + 2 * √(weight B 0 * weight B 1 - (B.m 0 1).re ^ 2))) := by
  obtain ⟨v, w, as, bs, al, bl, hv, hw, htr, hdet, -, hsv, hsw, -, -, hsym, -, -, -⟩ :=
    real_gauge_data B hB hg
  have hsum : weight B 0 + weight B 1 = 1 := by simpa [Fin.sum_univ_two] using weight_sum B
  set b0 := weight B 0
  set b1 := weight B 1
  set c := (B.m 0 1).re
  set δ := √(b0 * b1 - c ^ 2)
  have hsv' := Real.sq_sqrt hv.le
  have hsw' := Real.sq_sqrt hw.le
  have hδ : δ = √v * √w := by rw [← Real.sqrt_mul hv.le, hdet]
  have hκ : √(1 + 2 * δ) = √v + √w := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), hδ]
    nlinarith
  rw [hsym, hκ]
  have hκpos : 0 < √v + √w := by positivity
  suffices h : as * b0 + bs = (b0 + δ) / (√v + √w) ∧ as * b1 + bs = (b1 + δ) / (√v + √w) ∧
      as * c = c / (√v + √w) by
    rw [h.1, h.2.1, h.2.2]
  by_cases hvw : v = w
  · subst hvw
    have e1 : (b0 + b1) ^ 2 = 4 * v ^ 2 := by rw [← htr]; ring
    have hc2 : (b0 - b1) ^ 2 + 4 * c ^ 2 = 0 := by nlinarith
    have hc : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (by nlinarith [sq_nonneg (b0 - b1), sq_nonneg c])
    have hb : b0 = b1 := by nlinarith [sq_nonneg (b0 - b1), sq_nonneg c]
    have h0 : b0 = v := by linarith
    have h1 : b1 = v := by linarith
    have hs : as * v + bs = √v := hsv
    rw [hc, h0, h1, hs, hδ]
    refine ⟨?_, ?_, by simp⟩ <;> field_simp <;> nlinarith
  · have hne : √v - √w ≠ 0 := by
      intro h
      apply hvw
      rw [← hsv', ← hsw', sub_eq_zero.mp h]
    have has : as = 1 / (√v + √w) := by
      have e : as * (v - w) = √v - √w := by linarith
      have e' : v - w = (√v - √w) * (√v + √w) := by nlinarith
      rw [e'] at e
      have h1 := mul_right_cancel₀ hne (show (as * (√v + √w)) * (√v - √w) = 1 * (√v - √w) by
        linear_combination e)
      exact eq_div_of_mul_eq hκpos.ne' h1
    have hbs : bs = δ / (√v + √w) := by
      rw [hδ]
      have e : bs = √v - as * v := by linarith
      rw [e, has]
      field_simp
      nlinarith
    rw [has, hbs]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Bounds on an affine interpolant of `log` at the two eigenvalues `l ≤ u` of a positive real
symmetric matrix with diagonal `a > b` and coupling `c ≥ 0`. -/
private theorem log_interp_bounds {a b c u l ν β : ℝ} (hc : 0 ≤ c) (hab : b < a) (hl : 0 < l)
    (hlu : l ≤ u) (hsum : u + l = a + b) (hprod : u * l = a * b - c ^ 2) (hν : 0 ≤ ν)
    (hu : ν * u + β = log u) (hl' : ν * l + β = log l) :
    ν * c ≤ c * log ((a + b) ^ 2 / (a * b - c ^ 2)) / (a - b) ∧
    log a - (ν * a + β) ≤ c ^ 2 * log ((a + b) ^ 2 / (a * b - c ^ 2)) / (a - b) ^ 2 ∧
    log b - (ν * b + β) ≤ log (b * (a + b) / (a * b - c ^ 2)) := by
  have hu0 : 0 < u := hl.trans_le hlu
  have hd : 0 < a * b - c ^ 2 := by rw [← hprod]; positivity
  have equ : (u - a) * (u - b) = c ^ 2 := by
    have : l = a + b - u := by linarith
    subst this
    nlinarith
  have eql : (l - a) * (l - b) = c ^ 2 := by
    have : u = a + b - l := by linarith
    subst this
    nlinarith
  have hub : a - b ≤ u - b := by
    by_contra h
    have h1 : u - b < a - b := not_le.mp h
    have h2 : 0 < u - b := by linarith
    have : u - a < 0 := by linarith
    nlinarith [sq_nonneg c]
  have hub' : 0 < u - b := by linarith
  have hua : 0 ≤ u - a := by linarith
  have hla : l - a < 0 := by linarith
  have hlb : l ≤ b := by
    by_contra h
    have h := not_le.mp h
    nlinarith [sq_nonneg c]
  have hb : 0 < b := hl.trans_le hlb
  have ha : 0 < a := hb.trans hab
  have hab' : 0 < a - b := sub_pos.mpr hab
  have hul : a - b ≤ u - l := by linarith
  have hνeq : ν * (u - l) = log u - log l := by linarith
  set Lg := log ((a + b) ^ 2 / (a * b - c ^ 2))
  have hlog : log u - log l ≤ Lg := by
    rw [← Real.log_div hu0.ne' hl.ne']
    apply Real.log_le_log (div_pos hu0 hl)
    rw [div_le_div_iff₀ hl hd, ← hprod]
    have : u ≤ a + b := by linarith
    have hu2 : u ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hu2 hl.le]
  have hlog0 : 0 ≤ log u - log l := sub_nonneg.mpr (Real.log_le_log hl hlu)
  have hν' : ν ≤ Lg / (a - b) := by
    rw [le_div_iff₀ hab']
    nlinarith
  have hLg : 0 ≤ Lg := hlog0.trans hlog
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, mul_comm ν c]
    exact mul_le_mul_of_nonneg_left hν' hc
  · have e : ν * a + β = log u - ν * (u - a) := by linarith
    rw [e]
    have h1 : log a ≤ log u := Real.log_le_log ha (by linarith)
    have h2 : u - a ≤ c ^ 2 / (a - b) := by
      rw [le_div_iff₀ hab']
      nlinarith
    have h3 : ν * (u - a) ≤ Lg / (a - b) * (c ^ 2 / (a - b)) :=
      mul_le_mul hν' h2 hua (div_nonneg hLg hab'.le)
    calc log a - (log u - ν * (u - a)) ≤ ν * (u - a) := by linarith
      _ ≤ Lg / (a - b) * (c ^ 2 / (a - b)) := h3
      _ = c ^ 2 * Lg / (a - b) ^ 2 := by field_simp
  · have e : ν * b + β = log l + ν * (b - l) := by linarith
    rw [e]
    have h1 : 0 ≤ ν * (b - l) := mul_nonneg hν (by linarith)
    have h2 : log b - log l ≤ log (b * (a + b) / (a * b - c ^ 2)) := by
      rw [← Real.log_div hb.ne' hl.ne']
      apply Real.log_le_log (div_pos hb hl)
      rw [div_le_div_iff₀ hl hd, ← hprod]
      have : u ≤ a + b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hb hl).le]
    linarith

/-- Trace and determinant of a real symmetric qubit observable through its eigenvalues. -/
private theorem eigen_trace_det (T : QubitObservable) {a b c : ℝ} (hT : T.mat = sym a b c) :
    T.H.eigenvalues 0 + T.H.eigenvalues 1 = a + b ∧
    T.H.eigenvalues 0 * T.H.eigenvalues 1 = a * b - c ^ 2 := by
  constructor
  · have ht := T.H.trace_eq_sum_eigenvalues
    rw [congrArg Matrix.trace hT, Fin.sum_univ_two] at ht
    have e : (sym a b c).trace = ((a + b : ℝ) : ℂ) := by simp [sym, Matrix.trace_fin_two]
    rw [e] at ht
    exact Complex.ofReal_injective (by simpa using ht.symm)
  · have hd := T.H.det_eq_prod_eigenvalues
    rw [congrArg Matrix.det hT, Fin.prod_univ_two] at hd
    have e : (sym a b c).det = ((a * b - c ^ 2 : ℝ) : ℂ) := by
      simp [sym, Matrix.det_fin_two]
      ring
    rw [e] at hd
    exact Complex.ofReal_injective (by simpa using hd.symm)

/-- The logarithm of a real symmetric qubit observable with spectral midpoint `m` and
relative half-width `κ`. Its affine interpolant takes the values `log (m * (1 ± κ))`. -/
theorem log_entries_normalized (T : QubitObservable) (hT : T.mat.PosDef) {m e h κ : ℝ}
    (hκ : 0 < κ) (hκ2 : κ^2 = e^2 + h^2)
    (hs : T.mat = sym (m*(1+e)) (m*(1-e)) (m*h)) :
    let A := (log (m*(1+κ)) + log (m*(1-κ))) / 2
    let D := (log (m*(1+κ)) - log (m*(1-κ))) / (2*κ)
    (T.log.mat 0 0).re = A + e*D ∧ (T.log.mat 1 1).re = A - e*D ∧
      (T.log.mat 0 1).re = h*D := by
  dsimp only
  obtain ⟨tr, det⟩ := eigen_trace_det T hs
  set v := T.H.eigenvalues 0
  set w := T.H.eigenvalues 1
  have he : (v - m*(1+κ)) * (v - m*(1-κ)) = 0 := by
    linear_combination v*tr - det - m^2*hκ2
  obtain ⟨ν, β, -, hI, hK⟩ := cfc_affine_interp T Real.log
    (fun i j hij ↦ Real.log_le_log (hT.eigenvalues_pos i) hij)
  have hv : ν*v+β = log v := hI 0
  have hw : ν*w+β = log w := hI 1
  have hi : ν*(m*(1+κ))+β = log (m*(1+κ)) ∧ ν*(m*(1-κ))+β = log (m*(1-κ)) := by
    rcases mul_eq_zero.mp he with he | he
    · have hv' : v = m*(1+κ) := sub_eq_zero.mp he
      have hw' : w = m*(1-κ) := by linarith only [tr, hv']
      exact ⟨hv' ▸ hv, hw' ▸ hw⟩
    · have hv' : v = m*(1-κ) := sub_eq_zero.mp he
      have hw' : w = m*(1+κ) := by linarith only [tr, hv']
      exact ⟨hw' ▸ hw, hv' ▸ hv⟩
  obtain ⟨k₀, k₁, k₂⟩ := affine_entries T ν β
  rw [← hK, hs] at k₀ k₁ k₂
  simp only [sym, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_re] at k₀ k₁ k₂
  change (T.log.mat 0 0).re = _ at k₀
  change (T.log.mat 1 1).re = _ at k₁
  change (T.log.mat 0 1).re = _ at k₂
  rw [k₀, k₁, k₂, ← hi.1, ← hi.2]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Entries of the logarithm of a positive real symmetric qubit matrix.** With diagonal
`a > b`, coupling `c ≥ 0` and determinant `d = ab - c²`, we bound the two diagonal Jensen gaps
and the off-diagonal log entry explicitly and prove the latter is nonnegative. -/
theorem log_entries_le (T : QubitObservable) (hT : T.mat.PosDef) {a b c : ℝ}
    (hs : T.mat = sym a b c) (hc : 0 ≤ c) (hab : b < a) :
    0 ≤ (T.log.mat 0 1).re ∧
    (T.log.mat 0 1).re ≤ c * log ((a + b) ^ 2 / (a * b - c ^ 2)) / (a - b) ∧
    log a - (T.log.mat 0 0).re ≤ c ^ 2 * log ((a + b) ^ 2 / (a * b - c ^ 2)) / (a - b) ^ 2 ∧
    log b - (T.log.mat 1 1).re ≤ log (b * (a + b) / (a * b - c ^ 2)) := by
  obtain ⟨ν, β, hν, hI, hK⟩ := cfc_affine_interp T Real.log
    (fun i j h ↦ Real.log_le_log (hT.eigenvalues_pos i) h)
  obtain ⟨k00, k11, k01⟩ := affine_entries T ν β
  rw [← hK] at k00 k11 k01
  change (T.log.mat 0 0).re = _ at k00
  change (T.log.mat 1 1).re = _ at k11
  change (T.log.mat 0 1).re = _ at k01
  have e00 : (T.mat 0 0).re = a := by rw [hs]; simp [sym]
  have e11 : (T.mat 1 1).re = b := by rw [hs]; simp [sym]
  have e01 : (T.mat 0 1).re = c := by rw [hs]; simp [sym]
  rw [e00] at k00
  rw [e11] at k11
  rw [e01] at k01
  rw [k00, k11, k01]
  obtain ⟨hsum, hprod⟩ := eigen_trace_det T hs
  have h0 := hT.eigenvalues_pos 0
  have h1 := hT.eigenvalues_pos 1
  refine ⟨mul_nonneg hν hc, ?_⟩
  rcases le_total (T.H.eigenvalues 1) (T.H.eigenvalues 0) with h | h
  · exact log_interp_bounds hc hab h1 h hsum hprod hν (hI 0) (hI 1)
  · exact log_interp_bounds hc hab h0 h (by linarith) (by linarith) hν (hI 1) (hI 0)

/-- The unnormalized square root `S_ε` with rows `(1, σε)` and `(σε, ε)` of the approximating
reference. -/
def familyRoot (σ ε : ℝ) : Matrix Qubit Qubit ℂ := sym 1 ε (σ * ε)

/-- The trace `1 + ε² (1 + 2σ²)` of `S_ε²`. -/
def familyTrace (σ ε : ℝ) : ℝ := 1 + ε ^ 2 * (1 + 2 * σ ^ 2)

theorem familyTrace_pos (σ ε : ℝ) : 0 < familyTrace σ ε := by
  unfold familyTrace
  positivity

private theorem familyConj_mat (σ ε : ℝ) :
    (((familyTrace σ ε)⁻¹ • (1 : QubitObservable)).conj (familyRoot σ ε)).mat =
      sym ((1 + σ ^ 2 * ε ^ 2) / familyTrace σ ε) (ε ^ 2 * (1 + σ ^ 2) / familyTrace σ ε)
        (σ * ε * (1 + ε) / familyTrace σ ε) := by
  rw [HermitianMat.conj_apply_mat, HermitianMat.mat_smul, HermitianMat.mat_one]
  have hT : (familyTrace σ ε : ℂ) ≠ 0 := by exact_mod_cast (familyTrace_pos σ ε).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [familyRoot, sym, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    field_simp
  ring

/-- The approximating reference `B_ε = S_ε² / tr (S_ε²)`. -/
def familyState (σ ε : ℝ) : QubitState where
  M := ((familyTrace σ ε)⁻¹ • (1 : QubitObservable)).conj (familyRoot σ ε)
  nonneg := HermitianMat.conj_nonneg _
    (smul_nonneg (inv_nonneg.mpr (familyTrace_pos σ ε).le) zero_le_one)
  tr := by
    rw [HermitianMat.trace_eq_re_trace, familyConj_mat]
    have hT := (familyTrace_pos σ ε).ne'
    simp only [sym, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]
    field_simp
    unfold familyTrace
    ring

theorem familyState_m (σ ε : ℝ) :
    (familyState σ ε).m =
      sym ((1 + σ ^ 2 * ε ^ 2) / familyTrace σ ε) (ε ^ 2 * (1 + σ ^ 2) / familyTrace σ ε)
        (σ * ε * (1 + ε) / familyTrace σ ε) :=
  familyConj_mat σ ε

theorem familyState_posDef {σ ε : ℝ} (hε : 0 < ε) (hσε : σ ^ 2 * ε < 1) :
    (familyState σ ε).m.PosDef := by
  apply HermitianMat.conj_posDef
  · rw [HermitianMat.mat_smul, HermitianMat.mat_one]
    exact Matrix.PosDef.one.smul (inv_pos.mpr (familyTrace_pos σ ε))
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h : (familyRoot σ ε).det = ((ε * (1 - σ ^ 2 * ε) : ℝ) : ℂ) := by
      simp [familyRoot, sym, Matrix.det_fin_two]
      ring
    rw [h]
    have : 0 < ε * (1 - σ ^ 2 * ε) := mul_pos hε (by linarith)
    exact_mod_cast this.ne'

theorem familyState_weight (σ ε : ℝ) :
    weight (familyState σ ε) 0 = (1 + σ ^ 2 * ε ^ 2) / familyTrace σ ε ∧
    weight (familyState σ ε) 1 = ε ^ 2 * (1 + σ ^ 2) / familyTrace σ ε := by
  simp [weight, familyState_m, sym, -Complex.ofReal_div]

theorem familyState_offDiag (σ ε : ℝ) :
    (familyState σ ε).m 0 1 = ((σ * ε * (1 + ε) / familyTrace σ ε : ℝ) : ℂ) := by
  simp [familyState_m, sym, -Complex.ofReal_div]

theorem familyState_gauge {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) : 0 ≤ (familyState σ ε).m 0 1 := by
  rw [familyState_offDiag]
  have := familyTrace_pos σ ε
  exact_mod_cast (by positivity : 0 ≤ σ * ε * (1 + ε) / familyTrace σ ε)

/-- The square root of `B_ε` is `S_ε / √(tr S_ε²)`. -/
theorem familyState_sqrt {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) (hσε : σ ^ 2 * ε < 1) :
    (familyState σ ε).M.sqrt.mat =
      sym (1 / √(familyTrace σ ε)) (ε / √(familyTrace σ ε)) (σ * ε / √(familyTrace σ ε)) := by
  rw [sqrt_mat_eq _ (familyState_posDef hε hσε) (familyState_gauge hσ hε),
    (familyState_weight σ ε).1, (familyState_weight σ ε).2, familyState_offDiag, Complex.ofReal_re]
  set T := familyTrace σ ε
  have hT : 0 < T := familyTrace_pos σ ε
  have hsT := Real.sq_sqrt hT.le
  have hsT0 : 0 < √T := Real.sqrt_pos.mpr hT
  have hδ : √((1 + σ ^ 2 * ε ^ 2) / T * (ε ^ 2 * (1 + σ ^ 2) / T) - (σ * ε * (1 + ε) / T) ^ 2) =
      ε * (1 - σ ^ 2 * ε) / T := by
    rw [← Real.sqrt_sq (show 0 ≤ ε * (1 - σ ^ 2 * ε) / T by
      have : 0 ≤ 1 - σ ^ 2 * ε := by linarith
      positivity)]
    congr 1
    field_simp
    ring
  have hκ : √(1 + 2 * (ε * (1 - σ ^ 2 * ε) / T)) = (1 + ε) / √T := by
    rw [← Real.sqrt_sq (show 0 ≤ 1 + ε by linarith), ← Real.sqrt_div' _ hT.le]
    congr 1
    field_simp
    simp only [T, familyTrace]
    ring
  rw [hδ, hκ]
  have h1 : 0 < 1 + ε := by linarith
  have e0 : ((1 + σ ^ 2 * ε ^ 2) / T + ε * (1 - σ ^ 2 * ε) / T) / ((1 + ε) / √T) = 1 / √T := by
    field_simp
    rw [hsT]
    ring
  have e1 : (ε ^ 2 * (1 + σ ^ 2) / T + ε * (1 - σ ^ 2 * ε) / T) / ((1 + ε) / √T) = ε / √T := by
    field_simp
    rw [hsT]
    ring
  have e2 : σ * ε * (1 + ε) / T / ((1 + ε) / √T) = σ * ε / √T := by
    field_simp
    rw [hsT]
  rw [e0, e1, e2]

/-- The family has matched ratio exactly `σ`. -/
theorem familyState_matchedSigma {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) (hσε : σ ^ 2 * ε < 1) :
    matchedSigma (familyState σ ε) = σ := by
  have hsT0 : 0 < √(familyTrace σ ε) := Real.sqrt_pos.mpr (familyTrace_pos σ ε)
  rw [matchedSigma, familyState_sqrt hσ hε hσε]
  simp only [sym, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_re]
  field_simp

/-- The recovered overlap in the entries of a real symmetric square root. -/
theorem overlap_eq (B : QubitState) {a b c : ℝ} (hs : B.M.sqrt.mat = sym a b c) (ha : 0 < a)
    (hb : 0 < b) (h0 : a ^ 2 + c ^ 2 = weight B 0) (h1 : b ^ 2 + c ^ 2 = weight B 1)
    {p : ℝ} (hp : 0 ≤ p) (z : ℝ) :
    quadratic (recoveryAt B p) p z =
      p * (p + (c / a) ^ 2 * (1 - p) + 2 * (c / a) * √(p * (1 - p)) * z) / (1 + (c / a) ^ 2) +
        (1 - p) * ((c / b) ^ 2 * p + (1 - p) + 2 * (c / b) * √(p * (1 - p)) * z) /
          (1 + (c / b) ^ 2) := by
  simp only [quadratic, recoveryAt, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat,
    hs, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, probs, Matrix.diagonal, -Complex.ofReal_div]
  rw [← h0, ← h1, Real.sqrt_mul hp]
  have hA : 0 < a ^ 2 + c ^ 2 := by positivity
  have hB : 0 < b ^ 2 + c ^ 2 := by positivity
  field_simp
  ring

/-- **The slack as the limiting slack plus Jensen gaps.** For a faithful reference whose square
root is real symmetric with entries `a, b, c`, on each latitude `0 < p < 1` the slack differs from the limiting slack at
`σ = c / b` by the overlap ratio, the term `p log (1 + α²)` with `α = c / a`, the two diagonal
Jensen gaps of `log √B` and its off-diagonal entry. -/
theorem latitudeSlack_eq_limitSlack_add (B : QubitState) (hB : B.m.PosDef) {a b c : ℝ}
    (hs : B.M.sqrt.mat = sym a b c) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    latitudeSlack B p z = limitSlack (c / b) p z +
      (log (quadratic (recoveryAt B p) p z) -
        log (p ^ 2 + (1 - p) * ((c / b) ^ 2 * p + (1 - p) + 2 * (c / b) * √(p * (1 - p)) * z) /
          (1 + (c / b) ^ 2))) +
      p * log (1 + (c / a) ^ 2) + 2 * p * (log a - (B.M.sqrt.log.mat 0 0).re) +
      2 * (1 - p) * (log b - (B.M.sqrt.log.mat 1 1).re) -
      4 * √p * √(1 - p) * z * (B.M.sqrt.log.mat 0 1).re := by
  obtain ⟨ha, hb, h0, h1⟩ := sqrt_sq_entries B hB hs
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hK : quadratic B.M.log p z = 2 * (p * (B.M.sqrt.log.mat 0 0).re +
      (1 - p) * (B.M.sqrt.log.mat 1 1).re + 2 * √p * √(1 - p) * z * (B.M.sqrt.log.mat 0 1).re) := by
    rw [log_eq_twice_log_sqrt B hB]
    simp only [quadratic, HermitianMat.mat_smul, Matrix.smul_apply, Complex.real_smul,
      Complex.re_ofReal_mul]
    ring
  have logs (x : ℝ) (hx : 0 < x) : log (x ^ 2 + c ^ 2) = 2 * log x + log (1 + (c / x) ^ 2) := by
    rw [show x ^ 2 + c ^ 2 = x ^ 2 * (1 + (c / x) ^ 2) by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  unfold latitudeSlack
  rw [hK, limitSlack_eq]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.log_div hp.1.ne' (weight_pos B hB 0).ne', Real.log_div hq.ne' (weight_pos B hB 1).ne',
    ← h0, ← h1, logs a ha, logs b hb]
  ring

/-- Small positive parameters, where the family is faithful and its root has `a > b`. -/
private theorem eventually_small (σ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 / 2 ∧ σ ^ 2 * ε < 1 / 2 := by
  have t : Tendsto (fun ε : ℝ ↦ σ ^ 2 * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_id :
      Tendsto (fun ε : ℝ ↦ σ ^ 2 * ε) (𝓝 0) (𝓝 (σ ^ 2 * 0)))
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 / 2 ∧ σ ^ 2 * ε < 1 / 2 :=
    (eventually_lt_nhds (by norm_num)).and (t.eventually (eventually_lt_nhds (by norm_num)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with ε h1 h2
  exact ⟨h1, h2⟩

/-- The logarithmic factor `log ((1+ε)² / (ε (1 - σ² ε)))` in the bounds on the Jensen gaps. -/
private def gapLog (σ ε : ℝ) : ℝ := log ((1 + ε) ^ 2 / (ε * (1 - σ ^ 2 * ε)))

private theorem tendsto_mul_gapLog (σ : ℝ) :
    Tendsto (fun ε ↦ ε * gapLog σ ε) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun ε : ℝ ↦ ε * log (1 + ε)) 0 :=
    continuousAt_id.mul ((continuousAt_const.add continuousAt_id).log (by norm_num))
  have h2 : ContinuousAt (fun ε : ℝ ↦ ε * log (1 - σ ^ 2 * ε)) 0 :=
    continuousAt_id.mul ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).log
      (by norm_num))
  have h3 : ContinuousAt (fun ε : ℝ ↦ ε * log ε) 0 := Real.continuous_mul_log.continuousAt
  have hc : Tendsto (fun ε : ℝ ↦ 2 * (ε * log (1 + ε)) - ε * log ε - ε * log (1 - σ ^ 2 * ε))
      (𝓝 0) (𝓝 0) := by
    have h := (((h1.const_mul 2).sub h3).sub h2).tendsto
    convert h using 2
    simp
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_small σ] with ε hε
  obtain ⟨h0, -, hs⟩ := hε
  have hq : 0 < 1 - σ ^ 2 * ε := by linarith
  unfold gapLog
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul h0.ne' hq.ne']
  push_cast
  ring

/-- Bounds on the two diagonal Jensen gaps and the off-diagonal log entry for `√B_ε`. -/
private theorem family_gaps {σ ε : ℝ} (hσ : 0 ≤ σ) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hσε : σ ^ 2 * ε < 1 / 2) :
    0 ≤ ((familyState σ ε).M.sqrt.log.mat 0 1).re ∧
    ((familyState σ ε).M.sqrt.log.mat 0 1).re ≤ σ / (1 - ε) * (ε * gapLog σ ε) ∧
    0 ≤ log (1 / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 0 0).re ∧
    log (1 / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 0 0).re ≤
      σ ^ 2 * ε / (1 - ε) ^ 2 * (ε * gapLog σ ε) ∧
    0 ≤ log (ε / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 1 1).re ∧
    log (ε / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 1 1).re ≤
      log ((1 + ε) / (1 - σ ^ 2 * ε)) := by
  have hσε' : σ ^ 2 * ε < 1 := by linarith
  have hB := familyState_posDef hε hσε'
  have hSpos := HermitianMat.sqrt_posDef hB
  have hS := familyState_sqrt hσ hε hσε'
  set T := familyTrace σ ε
  have hT : 0 < T := familyTrace_pos σ ε
  have hsT := Real.sq_sqrt hT.le
  have hk : 0 < √T := Real.sqrt_pos.mpr hT
  have hq : 0 < 1 - σ ^ 2 * ε := by linarith
  have hc : 0 ≤ σ * ε / √T := by positivity
  have hab : ε / √T < 1 / √T := div_lt_div_of_pos_right (by linarith) hk
  obtain ⟨g0, gU, l0U, l1U⟩ := log_entries_le _ hSpos hS hc hab
  have e1 : (1 / √T + ε / √T) ^ 2 / (1 / √T * (ε / √T) - (σ * ε / √T) ^ 2) =
      (1 + ε) ^ 2 / (ε * (1 - σ ^ 2 * ε)) := by
    field_simp
  have e2 : ε / √T * (1 / √T + ε / √T) / (1 / √T * (ε / √T) - (σ * ε / √T) ^ 2) =
      (1 + ε) / (1 - σ ^ 2 * ε) := by
    field_simp
  rw [e1] at gU l0U
  rw [e2] at l1U
  have d0 : (((familyState σ ε).M.sqrt.log.mat 0 0).re) ≤ log (1 / √T) := by
    have h := log_diagonal_le _ hSpos 0
    rwa [hS] at h
  have d1 : (((familyState σ ε).M.sqrt.log.mat 1 1).re) ≤ log (ε / √T) := by
    have h := log_diagonal_le _ hSpos 1
    rwa [hS] at h
  have h1ε : 0 < 1 - ε := by linarith
  refine ⟨g0, ?_, by linarith, ?_, by linarith, l1U⟩
  · convert gU using 1
    unfold gapLog
    field_simp
  · convert l0U using 1
    unfold gapLog
    field_simp

/-- **Pointwise convergence of the slack.** Along the family `B_ε`, the slack on every interior
latitude at every phase cosine `z ≥ -1` tends to the limiting slack with coupling `σ`. -/
theorem tendsto_latitudeSlack_family {σ p z : ℝ} (hσ : 0 < σ) (hp : p ∈ Ioo (0 : ℝ) 1) (hz : -1 ≤ z) :
    Tendsto (fun ε ↦ latitudeSlack (familyState σ ε) p z) (𝓝[>] 0) (𝓝 (limitSlack σ p z)) := by
  set q := 1 - p
  set r := √(p * q)
  set Y := p ^ 2 + q * (σ ^ 2 * p + q + 2 * σ * r * z) / (1 + σ ^ 2)
  have hY : 0 < Y := limit_overlap_pos hp hσ.le hz
  let F2 : ℝ → ℝ := fun ε ↦
    p * (p + (σ * ε) ^ 2 * q + 2 * (σ * ε) * r * z) / (1 + (σ * ε) ^ 2) +
      q * (σ ^ 2 * p + q + 2 * σ * r * z) / (1 + σ ^ 2)
  let L0 : ℝ → ℝ := fun ε ↦
    log (1 / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 0 0).re
  let L1 : ℝ → ℝ := fun ε ↦
    log (ε / √(familyTrace σ ε)) - ((familyState σ ε).M.sqrt.log.mat 1 1).re
  let Lg : ℝ → ℝ := fun ε ↦ ((familyState σ ε).M.sqrt.log.mat 0 1).re
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), limitSlack σ p z + (log (F2 ε) - log Y) +
      p * log (1 + (σ * ε) ^ 2) + 2 * p * L0 ε + 2 * q * L1 ε - 4 * √p * √q * z * Lg ε =
        latitudeSlack (familyState σ ε) p z := by
    filter_upwards [eventually_small σ] with ε hε
    obtain ⟨h0, h1, h2⟩ := hε
    have hσε : σ ^ 2 * ε < 1 := by linarith
    have hB := familyState_posDef h0 hσε
    have hs := familyState_sqrt hσ.le h0 hσε
    have hk : 0 < √(familyTrace σ ε) := Real.sqrt_pos.mpr (familyTrace_pos σ ε)
    obtain ⟨ha, hb, e0, e1⟩ := sqrt_sq_entries _ hB hs
    have hca : σ * ε / √(familyTrace σ ε) / (1 / √(familyTrace σ ε)) = σ * ε := by field_simp
    have hcb : σ * ε / √(familyTrace σ ε) / (ε / √(familyTrace σ ε)) = σ := by field_simp
    rw [latitudeSlack_eq_limitSlack_add _ hB hs hp z, overlap_eq _ hs ha hb e0 e1 hp.1.le z, hca, hcb]
  have hF : ContinuousAt (fun ε ↦ log (F2 ε)) 0 := by
    have hc : ContinuousAt F2 0 := by
      apply ContinuousAt.add _ continuousAt_const
      apply ContinuousAt.div _ (by fun_prop) (by positivity)
      fun_prop
    have h0 : F2 0 = Y := by simp [F2, Y, sq]
    exact hc.log (by rw [h0]; exact hY.ne')
  have t1 : Tendsto (fun ε ↦ log (F2 ε) - log Y) (𝓝[>] 0) (𝓝 0) := by
    have h := (hF.tendsto.sub_const (log Y)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [F2, Y, sq] using h
  have t2 : Tendsto (fun ε ↦ p * log (1 + (σ * ε) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ ↦ p * log (1 + (σ * ε) ^ 2)) 0 :=
      continuousAt_const.mul ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 + (σ * ε) ^ 2) 0).log
        (by norm_num))
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hcont (f : ℝ → ℝ) (hf : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have tg := tendsto_mul_gapLog σ
  have u0 : Tendsto (fun ε ↦ σ ^ 2 * ε / (1 - ε) ^ 2 * (ε * gapLog σ ε)) (𝓝[>] 0) (𝓝 0) := by
    have h := hcont (fun ε : ℝ ↦ σ ^ 2 * ε / (1 - ε) ^ 2)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    simpa using h.mul tg
  have u1 : Tendsto (fun ε : ℝ ↦ log ((1 + ε) / (1 - σ ^ 2 * ε))) (𝓝[>] 0) (𝓝 0) := by
    have h := hcont (fun ε : ℝ ↦ log ((1 + ε) / (1 - σ ^ 2 * ε)))
      ((ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).log (by norm_num))
    simpa using h
  have ug : Tendsto (fun ε ↦ σ / (1 - ε) * (ε * gapLog σ ε)) (𝓝[>] 0) (𝓝 0) := by
    have h := hcont (fun ε : ℝ ↦ σ / (1 - ε))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    simpa using h.mul tg
  have hgaps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ := (eventually_small σ).mono fun ε hε ↦
    family_gaps hσ.le hε.1 hε.2.1 hε.2.2
  have t3 : Tendsto L0 (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u0
      (hgaps.mono fun _ h ↦ h.2.2.1) (hgaps.mono fun _ h ↦ h.2.2.2.1)
  have t4 : Tendsto L1 (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u1
      (hgaps.mono fun _ h ↦ h.2.2.2.2.1) (hgaps.mono fun _ h ↦ h.2.2.2.2.2)
  have t5 : Tendsto Lg (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ug
      (hgaps.mono fun _ h ↦ h.1) (hgaps.mono fun _ h ↦ h.2.1)
  have hsum := ((((tendsto_const_nhds (x := limitSlack σ p z)).add t1).add t2).add
    (t3.const_mul (2 * p))).add (t4.const_mul (2 * q)) |>.sub (t5.const_mul (4 * √p * √q * z))
  simp only [add_zero, mul_zero, sub_zero] at hsum
  exact hsum.congr' hev

/-- A reference already in the real nonnegative gauge is its own real gauge. -/
theorem realGauge_eq_self (B : QubitState) (hg : 0 ≤ B.m 0 1) : realGauge B = B := by
  have hdiag (A : QubitState) (i : Qubit) : A.m i i = (weight A i : ℂ) := by
    apply Complex.ext
    · simp [weight]
    · have e := congrArg Complex.im (A.M.H.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at e
      change (A.m i i).im = 0
      change (A.M.mat i i).im = 0
      linarith
  have h01 : (realGauge B).m 0 1 = B.m 0 1 := by
    rw [realGauge_entry]
    exact (Complex.eq_coe_norm_of_nonneg hg).symm
  apply MState.ext_m
  ext i j : 1
  fin_cases i <;> fin_cases j
  · change (realGauge B).m 0 0 = B.m 0 0
    rw [hdiag, hdiag, weight_realGauge]
  · exact h01
  · exact ((realGauge B).M.H.apply 1 0).symm.trans ((congrArg star h01).trans (B.M.H.apply 1 0))
  · change (realGauge B).m 1 1 = B.m 1 1
    rw [hdiag, hdiag, weight_realGauge]

/-- **Convergence of the phase thresholds.** On every interior latitude the least good phase
cosine of `B_ε` tends to the limiting threshold. -/
theorem tendsto_phaseThreshold_family {σ p : ℝ} (hσ : 0 < σ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε ↦ phaseThreshold (familyState σ ε) p) (𝓝[>] 0)
      (𝓝 (limitThreshold (σ ^ 2) p)) := by
  have hp' := Ioo_subset_Icc_self hp
  set t := limitThreshold (σ ^ 2) p
  have ht := limitThreshold_mem hp' (sq_nonneg σ)
  have hfaith : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hB : (familyState σ ε).m.PosDef,
      0 ≤ (familyState σ ε).m 0 1 := by
    filter_upwards [eventually_small σ] with ε hε
    exact ⟨familyState_posDef hε.1 (by linarith [hε.2.2]), familyState_gauge hσ.le hε.1⟩
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), phaseThreshold (familyState σ ε) p ∈ Icc (-1 : ℝ) 0 := by
    filter_upwards [hfaith] with ε ⟨hB, hg⟩
    exact phaseThreshold_mem _ hB hg hp'
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha1 : a < -1
    · filter_upwards [hmem] with ε h
      linarith [h.1]
    · set z := (a + t) / 2
      have hz : -1 ≤ z := by simp only [z]; linarith
      have hneg := limitSlack_neg hp hσ hz (by simp only [z]; linarith)
      filter_upwards [hfaith, (tendsto_latitudeSlack_family hσ hp hz).eventually (eventually_lt_nhds hneg)]
        with ε ⟨hB, hg⟩ hG
      by_contra hle
      have hle : phaseThreshold (familyState σ ε) p ≤ z := by
        simp only [z] at hle ⊢
        linarith [not_lt.mp hle]
      have hmemz : z ∈ Icc (phaseThreshold (familyState σ ε) p) 1 :=
        ⟨hle, by simp only [z]; linarith [ht.2]⟩
      rw [← good_cosines _ hB hg hp'] at hmemz
      linarith [hmemz.2]
  · intro b hb
    by_cases hb0 : 0 < b
    · filter_upwards [hmem] with ε h
      linarith [h.2]
    · set z := (t + b) / 2
      have hz : -1 ≤ z := by simp only [z]; linarith [ht.1]
      have hpos := limitSlack_pos hp hσ hz (by simp only [z]; linarith)
      filter_upwards [hfaith, (tendsto_latitudeSlack_family hσ hp hz).eventually (eventually_gt_nhds hpos)]
        with ε ⟨hB, hg⟩ hG
      have hz1 : z ∈ {w ∈ Icc (-1 : ℝ) 1 | 0 ≤ latitudeSlack (familyState σ ε) p w} :=
        ⟨⟨hz, by simp only [z]; linarith⟩, hG.le⟩
      rw [good_cosines _ hB hg hp'] at hz1
      simp only [z] at hz1 ⊢
      linarith [hz1.1]

/-- **Convergence of the latitude integrals.** The latitude integral of the good arcs of `B_ε`
tends to the limiting good fraction. -/
theorem tendsto_arc_integral_family {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ε ↦ ∫ p in (0 : ℝ)..1, arccos (phaseThreshold (familyState σ ε) p) / π)
      (𝓝[>] 0) (𝓝 (limitFraction (σ ^ 2))) := by
  rw [limitFraction_eq_integral]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
  · filter_upwards [eventually_small σ] with ε hε
    have hB := familyState_posDef (σ := σ) hε.1 (by linarith [hε.2.2])
    have h := intervalIntegrable_good_arc _ hB
    rw [realGauge_eq_self _ (familyState_gauge hσ.le hε.1)] at h
    rw [uIoc_of_le zero_le_one]
    exact h.1.aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ ae_of_all _ fun p _ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos pi_pos, abs_of_nonneg (arccos_nonneg _)]
    exact div_le_one_of_le₀ (arccos_le_pi _) pi_pos.le
  · exact intervalIntegrable_const
  · have h1 : ∀ᵐ p ∂(volume : Measure ℝ), p ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h1] with p hp1 hp
    rw [uIoc_of_le zero_le_one] at hp
    have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, lt_of_le_of_ne hp.2 hp1⟩
    exact ((continuous_arccos.tendsto _).comp (tendsto_phaseThreshold_family hσ hp')).div_const π

/-- The parameter `ε_n = 1 / ((n + 1) · 4 (1 + σ²))` of the approximating sequence. -/
def familyParam (σ : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) * (1 / (4 * (1 + σ ^ 2)))

private theorem familyParam_small (σ : ℝ) (n : ℕ) :
    0 < familyParam σ n ∧ familyParam σ n < 1 / 2 ∧ σ ^ 2 * familyParam σ n < 1 / 2 := by
  have h1 : 0 < 1 + σ ^ 2 := by positivity
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hle : familyParam σ n ≤ 1 / (4 * (1 + σ ^ 2)) := by
    unfold familyParam
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
    exact mul_le_of_le_one_left (by positivity) this
  have hpos : 0 < familyParam σ n := by unfold familyParam; positivity
  refine ⟨hpos, ?_, ?_⟩
  · calc familyParam σ n ≤ 1 / (4 * (1 + σ ^ 2)) := hle
      _ < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg σ]
  · calc σ ^ 2 * familyParam σ n ≤ σ ^ 2 * (1 / (4 * (1 + σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg σ)
      _ < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

theorem familyParam_posDef (σ : ℝ) (n : ℕ) : (familyState σ (familyParam σ n)).m.PosDef :=
  familyState_posDef (familyParam_small σ n).1 (by linarith [(familyParam_small σ n).2.2])

/-- The approximating references are ordered and keep their prescribed matched ratio. -/
theorem familyParam_ordered_matched {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    weight (familyState σ (familyParam σ n)) 1 ≤ weight (familyState σ (familyParam σ n)) 0 ∧
      matchedSigma (familyState σ (familyParam σ n)) = σ := by
  obtain ⟨he,hs,hp⟩ := familyParam_small σ n
  constructor
  · rw [(familyState_weight ..).1, (familyState_weight ..).2]
    apply div_le_div_of_nonneg_right _ (familyTrace_pos ..).le
    nlinarith [sq_nonneg (familyParam σ n-1/2)]
  · exact familyState_matchedSigma hσ he (by linarith)

theorem tendsto_familyParam (σ : ℝ) : Tendsto (familyParam σ) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (familyParam_small σ n).1⟩
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1 / (4 * (1 + σ ^ 2)))
  rw [zero_mul] at h
  exact h

/-- **Sharpness by convergence.** Along the faithful references `B_n` with matched ratio `σ > 0`,
the good fraction tends to the limiting good fraction `limitFraction (σ²)`. -/
theorem tendsto_goodFraction_family {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n ↦ goodFraction (familyState σ (familyParam σ n)) (familyParam_posDef σ n))
      atTop (𝓝 (limitFraction (σ ^ 2))) := by
  refine ((tendsto_arc_integral_family hσ).comp (tendsto_familyParam σ)).congr fun n ↦ ?_
  rw [Function.comp_apply, goodFraction_eq_integral,
    realGauge_eq_self _ (familyState_gauge hσ.le (familyParam_small σ n).1)]

/-- The infimum `c∗` of the good fraction over faithful qubit references. -/
def sharpConstant : ℝ := ⨅ B : {B : QubitState // B.m.PosDef}, goodFraction B.1 B.2

theorem bddBelow_goodFraction :
    BddBelow (range fun B : {B : QubitState // B.m.PosDef} ↦ goodFraction B.1 B.2) :=
  ⟨31 / 50, by rintro _ ⟨B, rfl⟩; exact goodFraction_ge B.1 B.2⟩

theorem sharpConstant_le (B : QubitState) (hB : B.m.PosDef) : sharpConstant ≤ goodFraction B hB :=
  ciInf_le bddBelow_goodFraction ⟨B, hB⟩

/-- **The upper bound `c∗ ≤ F_lim(ρ)` for every `ρ > 0`.** -/
theorem sharpConstant_le_limitFraction {ρ : ℝ} (hρ : 0 < ρ) : sharpConstant ≤ limitFraction ρ := by
  have h := tendsto_goodFraction_family (Real.sqrt_pos.mpr hρ)
  rw [Real.sq_sqrt hρ.le] at h
  exact ge_of_tendsto h (Eventually.of_forall fun n ↦ sharpConstant_le _ _)

/-- The uniform Lean bound passes to the infimum. -/
theorem le_sharpConstant : 31 / 50 ≤ sharpConstant := by
  have : Nonempty {B : QubitState // B.m.PosDef} := ⟨⟨_, familyParam_posDef 0 0⟩⟩
  exact le_ciInf fun B ↦ goodFraction_ge B.1 B.2

end PetzPinching
