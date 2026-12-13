import PetzPinching.States
import QuantumInfo.Entropy.Relative
import QuantumInfo.States.Mixed.Fidelity

/-! # Pure-state fidelity and finite relative entropies for ordinary Petz recovery -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- Bhattacharya's ordinary-Petz good-state inequality, with both finite entropies in nats. -/
def Good (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) : Prop :=
  let A := MState.pure x
  (-2 : ℝ) * Real.log (A.fidelity (recover A B hB)) ≤
    (qRelativeEnt A B).toReal - (qRelativeEnt (pinch A) (pinch B)).toReal

private theorem pure_spectrum (x : Ket Qubit) :
    spectrum ℝ (MState.pure x).m ⊆ {0, 1} :=
  IsIdempotentElem.spectrum_subset ℝ (MState.pure_mul_self x)

private theorem pure_sqrt_scale (x : Ket Qubit) (r : ℝ) :
    (r • (MState.pure x).M).sqrt = Real.sqrt r • (MState.pure x).M := by
  rw [HermitianMat.sqrt, ← HermitianMat.cfc_const_mul_id, ← HermitianMat.cfc_comp,
    ← HermitianMat.cfc_const_mul_id]
  apply HermitianMat.cfc_congr
  intro t ht
  rcases pure_spectrum x ht with (h | h)
  · simp [h]
  · simp [Set.mem_singleton_iff.mp h]

private theorem pure_log (x : Ket Qubit) : (MState.pure x).M.log = 0 := by
  rw [HermitianMat.log]
  calc
    _ = (MState.pure x).M.cfc (fun _ ↦ 0) := by
      apply HermitianMat.cfc_congr
      intro t ht
      rcases pure_spectrum x ht with (h | h)
      · simp [h]
      · simp [Set.mem_singleton_iff.mp h]
    _ = 0 := by simp [HermitianMat.cfc_const]

private theorem pure_sandwich (x : Ket Qubit) (T : QubitObservable) :
    T.conj (MState.pure x).m = expect x T • (MState.pure x).M := by
  apply HermitianMat.ext_iff.mpr
  rw [HermitianMat.conj_apply_mat]
  change (MState.pure x).m * T.mat * (MState.pure x).M.matᴴ = _
  rw [HermitianMat.conjTranspose_mat]
  change Matrix.vecMulVec x.vec (star x.vec) * T.mat *
    Matrix.vecMulVec x.vec (star x.vec) = expect x T • Matrix.vecMulVec x.vec (star x.vec)
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    ← Matrix.dotProduct_mulVec]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul, expect_eq]

/-- Squaring Physlib's root fidelity gives the pure input's expectation of the output. -/
theorem fidelity_pure_sq (x : Ket Qubit) (R : QubitState) :
    ((MState.pure x).fidelity R) ^ 2 = expect x R.M := by
  have hs : (MState.pure x).M.sqrt = (MState.pure x).M := by
    simpa using pure_sqrt_scale x 1
  rw [MState.fidelity, hs]
  change (R.M.conj (MState.pure x).m).sqrt.trace ^ 2 = _
  rw [pure_sandwich, pure_sqrt_scale, HermitianMat.trace_smul,
    MState.tr, mul_one, Real.sq_sqrt]
  exact HermitianMat.inner_ge_zero (MState.pure x).nonneg R.nonneg

private theorem pinch_posDef (B : QubitState) (hB : B.m.PosDef) : (pinch B).m.PosDef := by
  change (HermitianMat.diagonal ℂ (weight B)).mat.PosDef
  rw [HermitianMat.diagonal_mat, Matrix.posDef_diagonal_iff]
  simpa using weight_pos B hB

theorem entropy_finite (A B : QubitState) (hB : B.m.PosDef) :
    qRelativeEnt A B ≠ ⊤ ∧ qRelativeEnt (pinch A) (pinch B) ≠ ⊤ := by
  let _ := HermitianMat.nonSingular_of_posDef hB
  let _ := HermitianMat.nonSingular_of_posDef (pinch_posDef B hB)
  exact ⟨qRelativeEnt_ne_top, qRelativeEnt_ne_top⟩

private theorem entropy_real (A B : QubitState) (hB : B.m.PosDef) :
    (qRelativeEnt A B).toReal = ⟪A.M, A.M.log - B.M.log⟫_ℝ := by
  let _ := HermitianMat.nonSingular_of_posDef hB
  simpa using congrArg EReal.toReal (qRelativeEnt_rank (ρ := A) (σ := B))

theorem entropy_pure (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    (qRelativeEnt (MState.pure x) B).toReal = -expect x B.M.log := by
  simp [entropy_real _ _ hB, pure_log, expect]

theorem entropy_pinch (A B : QubitState) (hB : B.m.PosDef) :
    (qRelativeEnt (pinch A) (pinch B)).toReal = ∑ i, weight A i * Real.log (ratio A B i) := by
  rw [entropy_real _ _ (pinch_posDef B hB)]
  change ⟪HermitianMat.diagonal ℂ (weight A),
    (HermitianMat.diagonal ℂ (weight A)).log - (HermitianMat.diagonal ℂ (weight B)).log⟫_ℝ = _
  rw [HermitianMat.log, HermitianMat.log, HermitianMat.cfc_diagonal, HermitianMat.cfc_diagonal,
    ← HermitianMat.diagonal_sub, HermitianMat.inner_eq_re_trace]
  simp only [HermitianMat.diagonal_mat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    RCLike.re_to_complex, Complex.re_sum, Complex.mul_re, Pi.sub_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : weight A i = 0
  · simp [h]
  · rw [ratio, Real.log_div h (weight_pos B hB i).ne']
    change weight A i * (Real.log (weight A i) - Real.log (weight B i)) - 0 * 0 = _
    ring

/-- The exact slack after eliminating the two finite Umegaki entropies and root fidelity. -/
def slack (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) : ℝ :=
  let A := MState.pure x
  Real.log (expect x (recover A B hB).M) - expect x B.M.log -
    ∑ i, weight A i * Real.log (ratio A B i)

theorem good_iff_slack (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    Good x B hB ↔ 0 ≤ slack x B hB := by
  unfold Good slack
  dsimp only
  rw [entropy_pure _ _ hB, entropy_pinch _ _ hB, ← fidelity_pure_sq, Real.log_pow]
  norm_num
  constructor <;> intro h <;> linarith

end PetzPinching
