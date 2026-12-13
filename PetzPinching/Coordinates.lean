import PetzPinching.Matrix
import PetzPinching.Native

/-! # The one-variable slack on a fixed latitude of the Bloch sphere -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- Computational-basis probabilities of a pure state at latitude `p`. -/
def probs (p : ℝ) : Qubit → ℝ := ![p, 1-p]

/-- The recovered observable at latitude `p`; the pinched input has lost its phase. -/
def recoveryAt (B : QubitState) (p : ℝ) : QubitObservable :=
  (HermitianMat.diagonal ℂ (fun i ↦ probs p i / weight B i)).conj B.M.sqrt.mat

/-- Quadratic form at a fixed latitude, as an affine function of the phase cosine. -/
def quadratic (T : QubitObservable) (p z : ℝ) : ℝ :=
  p * (T.mat 0 0).re + (1-p) * (T.mat 1 1).re +
    2 * Real.sqrt p * Real.sqrt (1-p) * z * (T.mat 0 1).re

/-- Entropy loss plus twice the log root fidelity, parametrized by the phase cosine. -/
def latitudeSlack (B : QubitState) (p z : ℝ) : ℝ :=
  Real.log (quadratic (recoveryAt B p) p z) - quadratic B.M.log p z -
    ∑ i, probs p i * Real.log (probs p i / weight B i)

theorem pure_weight (x : Ket Qubit) (i : Qubit) :
    weight (MState.pure x) i = ‖x i‖ ^ 2 := by
  simp only [weight, MState.pure_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem pure_probs (x : Ket Qubit) :
    weight (MState.pure x) = probs (‖x 0‖ ^ 2) := by
  have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
  funext i
  fin_cases i <;> simp [pure_weight, probs]
  linarith

theorem recoveryAt_eq (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    (recover (MState.pure x) B hB).M = recoveryAt B (‖x 0‖ ^ 2) := by
  have e : ratio (MState.pure x) B = fun i ↦ probs (‖x 0‖ ^ 2) i / weight B i := by
    funext i
    exact congrArg (fun w : Qubit → ℝ ↦ w i / weight B i) (pure_probs x)
  change (HermitianMat.diagonal ℂ (ratio (MState.pure x) B)).conj _ = _
  rw [e]
  rfl

theorem recoveryAt_offDiag_real (B : QubitState) (p : ℝ) (h : 0 ≤ B.m 0 1) :
    ((recoveryAt B p).mat 0 1).im = 0 := by
  let S := B.M.sqrt
  have e := eq_sym S (cfc_offDiag_real B.M Real.sqrt (Complex.nonneg_iff.mp h).2.symm)
  rw [recoveryAt, HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat,
    HermitianMat.diagonal_mat]
  rw [show B.M.sqrt.mat = sym _ _ _ from e]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, Matrix.diagonal, -Complex.ofReal_div]

/-- `z` is any relative phase cosine representing the ket, including either pole. -/
def HasPhase (x : Ket Qubit) (z : ℝ) : Prop :=
  (conj (x 0) * x 1).re = ‖x 0‖ * ‖x 1‖ * z

/-- Every pure qubit admits a phase cosine. At a pole the value is immaterial. -/
theorem exists_phase (x : Ket Qubit) : ∃ z ∈ Set.Icc (-1 : ℝ) 1, HasPhase x z := by
  let r := ‖x 0‖ * ‖x 1‖
  let t := (conj (x 0) * x 1).re
  have ht : |t| ≤ r := by
    simpa [t, r, norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (conj (x 0) * x 1)
  have hr : 0 ≤ r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hr.eq_or_lt with h | h
  · have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa only [← h] using ht)
    exact ⟨0, ⟨by norm_num, by norm_num⟩, by change t = r * 0; simpa only [mul_zero] using ht0⟩
  · refine ⟨t/r, abs_le.mp ?_, ?_⟩
    · rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
      exact ht
    · change t = r * (t/r)
      field_simp

theorem expect_quadratic (x : Ket Qubit) (T : QubitObservable) (z : ℝ)
    (hT : (T.mat 0 1).im = 0) (hz : HasPhase x z) :
    expect x T = quadratic T (‖x 0‖ ^ 2) z := by
  have hn : 1 - ‖x 0‖ ^ 2 = ‖x 1‖ ^ 2 := by
    linarith [show ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 by simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized']
  rw [quadratic, hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hphase : ‖x 0‖ * ‖x 1‖ * z = (conj (x 0) * x 1).re := hz.symm
  rw [show 2 * ‖x 0‖ * ‖x 1‖ * z = 2 * (‖x 0‖ * ‖x 1‖ * z) by ring, hphase]
  have e := congrArg Complex.re (expect_eq x T)
  rw [Complex.ofReal_re, eq_sym T hT] at e
  rw [e]
  simp only [sym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Complex.star_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Ket.coe_fun_eq]
  ring

/-- Exact equivalence of the Physlib good-state inequality and the scalar phase test. -/
theorem good_iff_latitudeSlack (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hg : 0 ≤ B.m 0 1) (z : ℝ) (hz : HasPhase x z) :
    Good x B hB ↔ 0 ≤ latitudeSlack B (‖x 0‖ ^ 2) z := by
  rw [good_iff_slack, slack, recoveryAt_eq, expect_quadratic _ _ z
    (recoveryAt_offDiag_real B _ hg) hz, expect_quadratic _ B.M.log z
    (cfc_offDiag_real B.M Real.log (Complex.nonneg_iff.mp hg).2.symm) hz]
  simp [latitudeSlack, ratio, pure_probs]

/-- Bhattacharya's equal-pinching remark gives the entire latitude p₀ = B₀₀. -/
theorem good_equal_pinching_latitude (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hp : ‖x 0‖^2 = weight B 0) : Good x B hB := by
  have hw : weight (MState.pure x) = weight B := by
    have h0 := (pure_weight x 0).trans hp
    have hA := weight_sum (MState.pure x)
    have hB' := weight_sum B
    rw [Fin.sum_univ_two] at hA hB'
    funext i
    fin_cases i
    · exact h0
    · change weight (MState.pure x) 1 = weight B 1
      linarith
  have hd : ratio (MState.pure x) B = 1 := by
    funext i
    simp [ratio, hw, (weight_pos B hB i).ne']
  have hR : (recover (MState.pure x) B hB).M = B.M := by
    apply HermitianMat.ext
    simp only [recover, hd, HermitianMat.diagonal_one, HermitianMat.conj_apply_mat,
      HermitianMat.mat_one, Matrix.mul_one, HermitianMat.conjTranspose_mat, B.M.sqrt_sq B.nonneg]
  rw [good_iff_slack, slack, hR, hd]
  simpa using expect_log_le x B.M hB

end PetzPinching
