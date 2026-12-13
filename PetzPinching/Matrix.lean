import PetzPinching.States
import QuantumInfo.ForMathlib.HermitianMat.LogExp

/-! # Two-dimensional functional calculus and a diagonal majorant -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- A real symmetric qubit matrix with diagonal entries `a,b` and coupling `c`. -/
def sym (a b c : ℝ) : Matrix Qubit Qubit ℂ := !![(a : ℂ), (c : ℂ); (c : ℂ), (b : ℂ)]

/-- A qubit observable with real off-diagonal entry is real symmetric. -/
theorem eq_sym (T : QubitObservable) (h : (T.mat 0 1).im = 0) :
    T.mat = sym (T.mat 0 0).re (T.mat 1 1).re (T.mat 0 1).re := by
  have hd (i : Qubit) : (T.mat i i).im = 0 := by
    have e := congrArg Complex.im (T.H.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith
  have hc := T.H.apply 1 0
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [sym, -HermitianMat.mat_apply, ← hc, h, hd]

/-- On a two-point spectrum every real functional calculus is affine. -/
theorem cfc_affine (T : QubitObservable) (f : ℝ → ℝ) :
    ∃ a b : ℝ, T.cfc f = a • T + b • 1 := by
  let v := T.H.eigenvalues
  obtain ⟨a,b,hab⟩ : ∃ a b : ℝ, ∀ i, f (v i) = a * v i + b := by
    by_cases h : v 0 = v 1
    · exact ⟨0, f (v 1), fun i ↦ by fin_cases i <;> simp [h]⟩
    · let a := (f (v 0) - f (v 1)) / (v 0 - v 1)
      refine ⟨a, f (v 1) - a * v 1, ?_⟩
      intro i
      fin_cases i
      · change f (v 0) = a * v 0 + (f (v 1) - a * v 1)
        dsimp [a]
        field_simp [sub_ne_zero.mpr h]
        ring
      · change f (v 1) = a * v 1 + (f (v 1) - a * v 1)
        ring
  refine ⟨a, b, ?_⟩
  calc
    T.cfc f = T.cfc (fun t ↦ a * t + b) := by
      apply HermitianMat.cfc_congr
      intro t ht
      rw [T.H.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hab i
    _ = a • T + b • 1 := by
      rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const_mul_id, HermitianMat.cfc_const]

theorem cfc_offDiag_real (T : QubitObservable) (f : ℝ → ℝ) (h : (T.mat 0 1).im = 0) :
    ((T.cfc f).mat 0 1).im = 0 := by
  obtain ⟨a,b,e⟩ := cfc_affine T f
  rw [e]
  change (a • T.mat 0 1 + b • (1 : Matrix Qubit Qubit ℂ) 0 1).im = 0
  simp [Complex.real_smul, -HermitianMat.mat_apply, h]

/-- The off-diagonal sign of the positive square root follows from its square and trace. -/
theorem sqrt_offDiag_nonneg (B : QubitState) (hB : B.m.PosDef) (h : 0 ≤ B.m 0 1) :
    0 ≤ B.M.sqrt.mat 0 1 := by
  let S := B.M.sqrt
  have hs : S.mat.PosDef := HermitianMat.sqrt_posDef hB
  have ha : 0 < (S.mat 0 0).re := (Complex.pos_iff.mp hs.diag_pos).1
  have hb : 0 < (S.mat 1 1).re := (Complex.pos_iff.mp hs.diag_pos).1
  have hi : (S.mat 0 1).im = 0 :=
    cfc_offDiag_real B.M Real.sqrt (Complex.nonneg_iff.mp h).2.symm
  have e := congrArg (fun M : Matrix Qubit Qubit ℂ ↦ (M 0 1).re)
    (HermitianMat.sqrt_sq B.nonneg)
  change ((S.mat * S.mat) 0 1).re = (B.m 0 1).re at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    hi, mul_zero, zero_mul, sub_zero] at e
  apply Complex.nonneg_iff.mpr
  refine ⟨nonneg_of_mul_nonneg_right (a := (S.mat 0 0).re + (S.mat 1 1).re) ?_
    (add_pos ha hb), hi.symm⟩
  nlinarith [(Complex.nonneg_iff.mp h).1]

/-- For a positive aligned vector, subtracting the square root from the diagonal
majorant leaves a positive multiple of the outer product of `(s,-r)`. -/
theorem le_diagonal_of_aligned (T : QubitObservable) {a b c r s : ℝ}
    (hT : T.mat = sym a b c) (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 < s) :
    T ≤ HermitianMat.diagonal ℂ ![a + c*s/r, b + c*r/s] := by
  let v : Qubit → ℂ := ![(s : ℂ), -(r : ℂ)]
  have hd : (HermitianMat.diagonal ℂ ![a + c*s/r, b + c*r/s] - T).mat =
      (c/(r*s) : ℝ) • Matrix.vecMulVec v (star v) := by
    rw [HermitianMat.mat_sub, HermitianMat.diagonal_mat, hT]
    ext i j : 1
    change (Matrix.diagonal _ i j - sym a b c i j) = ((c/(r*s) : ℝ) : ℂ) * (v i * star (v j))
    fin_cases i <;> fin_cases j <;> simp [sym, v, Matrix.diagonal] <;>
      field_simp [hr.ne', hs.ne']
  rw [HermitianMat.le_iff, hd]
  exact (Matrix.PosSemidef.outer_self_conj v).smul (div_nonneg hc (mul_pos hr hs).le)

/-- The logarithm of a positive matrix is twice the logarithm of its square root. -/
theorem log_eq_twice_log_sqrt (B : QubitState) (hB : B.m.PosDef) :
    B.M.log = (2 : ℝ) • B.M.sqrt.log := by
  unfold HermitianMat.log HermitianMat.sqrt
  rw [← HermitianMat.cfc_comp, ← HermitianMat.cfc_const_mul]
  apply HermitianMat.cfc_congr_of_posDef hB
  intro t ht
  simp only [Function.comp_apply, Real.log_sqrt ht.le]
  ring

/-- Monotonicity of the real diagonal entries under matrix order. -/
theorem diagonal_entry_mono {T U : QubitObservable} (h : T ≤ U) (i : Qubit) :
    (T.mat i i).re ≤ (U.mat i i).re := by
  have hh := (Complex.nonneg_iff.mp ((HermitianMat.le_iff.mp h).diag_nonneg (i := i))).1
  change 0 ≤ (U.mat i i - T.mat i i).re at hh
  simpa [Complex.sub_re] using hh

/-- Functional calculus transfers the scalar tangent bound for the logarithm. -/
theorem log_le_tangent (T : QubitObservable) (hT : T.mat.PosDef) {a : ℝ} (ha : 0 < a) :
    T.log ≤ a⁻¹ • T + (Real.log a - 1) • 1 := by
  rw [HermitianMat.log, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_const,
    ← HermitianMat.cfc_add_apply]
  apply HermitianMat.cfc_le_cfc_of_PosDef _ _ _ hT
  intro t ht
  have e := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ht.ne' ha.ne'] at e
  simpa [div_eq_inv_mul] using (show Real.log t ≤ t/a + (Real.log a - 1) by linarith)

/-- Jensen's logarithm inequality in the spectral measure of a pure state. -/
theorem expect_log_le (x : Ket Qubit) (T : QubitObservable) (hT : T.mat.PosDef) :
    expect x T.log ≤ Real.log (expect x T) := by
  have ha := expect_pos_of_posDef x T hT
  have h := HermitianMat.inner_mono (MState.pure x).nonneg (log_le_tangent T hT ha)
  rw [HermitianMat.inner_add_right, HermitianMat.inner_smul_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_one, MState.tr, mul_one] at h
  change expect x T.log ≤ (expect x T)⁻¹ * expect x T + (Real.log (expect x T) - 1) at h
  simpa [ha.ne'] using h

/-- Jensen's logarithm inequality for one basis vector, including the two polar inputs. -/
theorem log_diagonal_le (T : QubitObservable) (hT : T.mat.PosDef) (i : Qubit) :
    (T.log.mat i i).re ≤ Real.log (T.mat i i).re := by
  let a := (T.mat i i).re
  have ha : 0 < a := (Complex.pos_iff.mp (hT.diag_pos (i := i))).1
  have h := log_le_tangent T hT ha
  have e := diagonal_entry_mono h i
  change _ ≤ (a⁻¹ • T.mat i i + (Real.log a - 1) • ((1 : Matrix Qubit Qubit ℂ) i i)).re at e
  rw [Matrix.one_apply_eq] at e
  change _ ≤ a⁻¹ * a - 0 * _ + ((Real.log a - 1) * 1 - 0 * 0) at e
  change _ ≤ Real.log a
  simpa [ha.ne'] using e

end PetzPinching
