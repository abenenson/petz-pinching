import PetzPinching.Hemisphere

/-! # Strictness at the polar pure states for nondiagonal references -/

noncomputable section
open scoped Matrix ComplexOrder
open ComplexConjugate
namespace PetzPinching

private theorem diag_not_eigenvalue (T : QubitObservable) (hT : T.mat.PosDef) (hc : T.mat 0 1 ≠ 0)
    (i j : Qubit) : T.H.eigenvalues j ≠ (T.mat i i).re := by
  intro h
  have he := T.H.eigenvalues_mem_spectrum_real j
  rw [h, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det] at he
  apply he
  apply isUnit_iff_ne_zero.mpr
  have hd (k : Qubit) : ((T.mat k k).re : ℂ) = T.mat k k :=
    Complex.ext rfl (Complex.pos_iff.mp hT.diag_pos).2
  have h10 : T.mat 1 0 ≠ 0 := by
    rw [← T.H.apply 1 0]
    simpa using hc
  rw [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  fin_cases i <;> simp [-HermitianMat.mat_apply, Matrix.smul_apply, Complex.real_smul, hd, hc,h10]

/-- Strict Jensen for the log at either diagonal entry of a nondiagonal faithful qubit. -/
theorem log_diagonal_lt (T : QubitObservable) (hT : T.mat.PosDef) (hc : T.mat 0 1 ≠ 0) (i : Qubit) :
    (T.log.mat i i).re < Real.log (T.mat i i).re := by
  let a := (T.mat i i).re
  have ha : 0 < a := (Complex.pos_iff.mp (hT.diag_pos (i := i))).1
  have h : (a⁻¹ • T + (Real.log a - 1) • 1 - T.log).mat.PosDef := by
    rw [HermitianMat.log, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_const,
      ← HermitianMat.cfc_add_apply, ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_posDef]
    intro j
    let t := T.H.eigenvalues j
    have ht : 0 < t := hT.eigenvalues_pos j
    have hn : t/a ≠ 1 := by
      intro he
      exact diag_not_eigenvalue T hT hc i j (by change t = a; simpa only [one_mul] using (div_eq_iff ha.ne').mp he)
    have hh := Real.log_lt_sub_one_of_pos (div_pos ht ha) hn
    rw [Real.log_div ht.ne' ha.ne'] at hh
    change 0 < a⁻¹ * t + (Real.log a - 1) - Real.log t
    rw [div_eq_inv_mul] at hh
    linarith
  have e := (Complex.pos_iff.mp (h.diag_pos (i := i))).1
  change 0 < (a⁻¹ • T.mat i i + (Real.log a - 1) • ((1 : Matrix Qubit Qubit ℂ) i i) -
    T.log.mat i i).re at e
  rw [Matrix.one_apply_eq] at e
  change 0 < (a⁻¹*a - 0*_ + ((Real.log a - 1)*1-0*0)) - (T.log.mat i i).re at e
  change _ < Real.log a
  simpa [ha.ne'] using e

theorem sqrt_nondiagonal (B : QubitState) (hne : B.m 0 1 ≠ 0) : B.M.sqrt.mat 0 1 ≠ 0 := by
  intro h
  apply hne
  have e := congrArg (fun T : Matrix Qubit Qubit ℂ ↦ T 0 1) (HermitianMat.sqrt_sq B.nonneg)
  change (B.M.sqrt.mat * B.M.sqrt.mat) 0 1 = B.m 0 1 at e
  rw [← e]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h, mul_zero, zero_mul, add_zero]

/-- Strict polar bound in arbitrary complex gauge. -/
theorem log_ref_diagonal_lt (B : QubitState) (hB : B.m.PosDef) (hne : B.m 0 1 ≠ 0) (i : Qubit) :
    (B.M.log.mat i i).re < 2 * Real.log (B.M.sqrt.mat i i).re := by
  rw [log_eq_twice_log_sqrt B hB]
  simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
  exact mul_lt_mul_of_pos_left
    (log_diagonal_lt B.M.sqrt (HermitianMat.sqrt_posDef hB) (sqrt_nondiagonal B hne) i)
    (by norm_num)

theorem overlap_pole (B : QubitState) (hB : B.m.PosDef) (i : Qubit) :
    ((recoveryAt B (if i = 0 then 1 else 0)).mat i i).re =
      (B.M.sqrt.mat i i).re^2 / weight B i := by
  let p : ℝ := if i = 0 then 1 else 0
  have hR : ((recoveryAt B p).mat i i).re = (B.M.sqrt.mat i i).re^2 / weight B i := by
    have hi (j : Qubit) : (B.M.sqrt.mat j j).im = 0 :=
      (Complex.pos_iff.mp ((HermitianMat.sqrt_posDef hB).diag_pos (i := j))).2.symm
    simp only [recoveryAt, HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat,
      HermitianMat.diagonal_mat, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [p, probs, Matrix.diagonal, -HermitianMat.mat_apply,
      Complex.mul_re, Complex.mul_im, hi] <;> ring
  exact hR

/-- Exact slack at either pole. Here the phase multiplies a zero coherence. -/
theorem latitudeSlack_pole (B : QubitState) (hB : B.m.PosDef) (i : Qubit) (z : ℝ) :
    latitudeSlack B (if i = 0 then 1 else 0) z =
      2 * Real.log (B.M.sqrt.mat i i).re - (B.M.log.mat i i).re := by
  let p : ℝ := if i = 0 then 1 else 0
  have hR := overlap_pole B hB i
  have hd := (Complex.pos_iff.mp ((HermitianMat.sqrt_posDef hB).diag_pos (i := i))).1
  have hb := weight_pos B hB i
  have hl : Real.log ((recoveryAt B p).mat i i).re =
      2 * Real.log (B.M.sqrt.mat i i).re - Real.log (weight B i) := by
    rw [hR, Real.log_div (pow_ne_zero _ hd.ne') hb.ne', Real.log_pow]
    norm_num
  change latitudeSlack B p z = _
  unfold latitudeSlack quadratic
  fin_cases i <;> norm_num [p, probs, Fin.sum_univ_two] at hl ⊢ <;> linarith

/-- Every boundary-phase latitude is strictly good for a nondiagonal faithful reference. -/
theorem latitudeSlack_zero_pos (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) (hne : B.m 0 1 ≠ 0)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) : 0 < latitudeSlack B p 0 := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    have e := latitudeSlack_pole B hB 1 0
    norm_num at e
    rw [e]
    exact sub_pos.mpr (log_ref_diagonal_lt B hB hne 1)
  rcases hp.2.eq_or_lt with h' | h'
  · subst p
    have e := latitudeSlack_pole B hB 0 0
    norm_num at e
    rw [e]
    exact sub_pos.mpr (log_ref_diagonal_lt B hB hne 0)
  exact latitudeSlack_zero_pos_of_interior B hB hg hne p ⟨h,h'⟩

end PetzPinching
