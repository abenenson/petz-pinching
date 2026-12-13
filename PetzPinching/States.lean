import QuantumInfo.States.Pure.Qubit
import QuantumInfo.States.Mixed.MState
import QuantumInfo.ForMathlib.HermitianMat.Sqrt

/-! # Diagonal pinching and the ordinary Petz output in the pinching basis -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
namespace PetzPinching

abbrev QubitState := MState Qubit
abbrev QubitObservable := HermitianMat Qubit ℂ

/-- The probability of measuring basis element `i`. -/
def weight (A : QubitState) (i : Qubit) : ℝ := (A.m i i).re

theorem weight_nonneg (A : QubitState) (i : Qubit) : 0 ≤ weight A i :=
  (Complex.nonneg_iff.mp (A.psd.diag_nonneg (i := i))).1

theorem weight_pos (B : QubitState) (hB : B.m.PosDef) (i : Qubit) : 0 < weight B i :=
  (Complex.pos_iff.mp (hB.diag_pos (i := i))).1

theorem weight_sum (A : QubitState) : ∑ i, weight A i = 1 := by
  simpa only [weight, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.one_re] using congrArg Complex.re A.tr'

/-- The channel output obtained by deleting the off-diagonal entries. -/
def pinch (A : QubitState) : QubitState where
  M := HermitianMat.diagonal ℂ (weight A)
  nonneg := by
    apply HermitianMat.zero_le_iff.mpr
    rw [HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    simpa using weight_nonneg A
  tr := (HermitianMat.trace_diagonal _).trans (weight_sum A)

/-- The diagonal of the pinched input divided entrywise by the pinched reference. -/
def ratio (A B : QubitState) (i : Qubit) : ℝ := weight A i / weight B i

/-- The ordinary Petz map evaluated on the pinched input. Pinching is self-adjoint,
and the sandwich by the inverse square root of the pinched reference is already
diagonal, with entries given by `ratio`. Conjugation by the reference square root remains. -/
def recover (A B : QubitState) (hB : B.m.PosDef) : QubitState where
  M := (HermitianMat.diagonal ℂ (ratio A B)).conj B.M.sqrt.mat
  nonneg := by
    apply HermitianMat.conj_nonneg
    apply HermitianMat.zero_le_iff.mpr
    rw [HermitianMat.diagonal_mat, Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨div_nonneg (weight_nonneg A i) (weight_nonneg B i), rfl⟩
  tr := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.conj_apply_mat,
      HermitianMat.conjTranspose_mat, Matrix.trace_mul_cycle, B.M.sqrt_sq B.nonneg,
      HermitianMat.diagonal_mat]
    change ((B.m * Matrix.diagonal (fun i ↦ (ratio A B i : ℂ))).trace).re = 1
    rw [← weight_sum A]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change weight B i * (weight A i / weight B i) = weight A i
      field_simp [(weight_pos B hB i).ne']

/-- The expectation of a Hermitian observable in a pure state. -/
def expect (x : Ket Qubit) (T : QubitObservable) : ℝ :=
  ⟪(MState.pure x).M, T⟫_ℝ

theorem expect_eq (x : Ket Qubit) (T : QubitObservable) :
    (expect x T : ℂ) = (star x.vec ⬝ᵥ (T.mat *ᵥ x.vec)) := by
  calc
    _ = ((MState.pure x).M.mat * T.mat).trace :=
      HermitianMat.inner_eq_trace_rc (MState.pure x).M T
    _ = _ := by
      rw [Matrix.trace_mul_comm]
      change (T.mat * Matrix.vecMulVec x.vec (star x.vec)).trace = _
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- A positive definite observable has strictly positive expectation in every ket. -/
theorem expect_pos_of_posDef (x : Ket Qubit) (T : QubitObservable) (hT : T.mat.PosDef) :
    0 < expect x T := by
  have hx : x.vec ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := x.exists_ne_zero
    exact hi (congrFun h i)
  have h := (Complex.pos_iff.mp (hT.dotProduct_mulVec_pos hx)).1
  rwa [← expect_eq, Complex.ofReal_re] at h

end PetzPinching
