import PetzPinching.Gauge
import Mathlib.Analysis.Convex.Jensen

/-! # Margenau–Hill quasiprobabilities for the pinching and reference eigenbases -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- Eigenket in the orthonormal basis chosen by the spectral theorem. -/
def referenceEigenket (B : QubitState) (j : Qubit) : Ket Qubit where
  vec := (B.M.H.eigenvectorBasis j).ofLp
  normalized' := by
    have he := EuclideanSpace.norm_sq_eq (B.M.H.eigenvectorBasis j)
    rw [B.M.H.eigenvectorBasis.orthonormal.1 j, one_pow] at he
    exact he.symm

/-- Real part of the Kirkwood–Dirac weight for the pinching outcome `i` and eigenoutcome `j`. -/
def margenauHill (x : Ket Qubit) (B : QubitState) (i j : Qubit) : ℝ :=
  let e := B.M.H.eigenvectorBasis j
  (conj (x i) * (inner ℂ e (WithLp.toLp 2 x.vec) * e i)).re

private theorem row_cfc (x : Ket Qubit) (B : QubitState) (f : ℝ → ℝ) (i : Qubit) :
    (conj (x i) * ((B.M.cfc f).mat *ᵥ x.vec) i).re =
      ∑ j, margenauHill x B i j * f (B.M.H.eigenvalues j) := by
  have h := B.M.cfc_mulVec_expansion f (WithLp.toLp 2 x.vec)
  have e := congrFun h i
  change ((B.M.cfc f).mat *ᵥ x.vec) i = _ at e
  rw [e]
  simp [margenauHill, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

theorem margenauHill_row (x : Ket Qubit) (B : QubitState) (i : Qubit) :
    ∑ j, margenauHill x B i j = weight (MState.pure x) i := by
  have h := row_cfc x B (fun _ ↦ 1) i
  rw [HermitianMat.cfc_const] at h
  simpa [pure_weight, Ket.coe_fun_eq, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using h.symm

private theorem expect_cfc (x : Ket Qubit) (B : QubitState) (f : ℝ → ℝ) :
    expect x (B.M.cfc f) = ∑ i, ∑ j, margenauHill x B i j * f (B.M.H.eigenvalues j) := by
  simp_rw [← row_cfc]
  simpa only [Complex.ofReal_re, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Ket.coe_fun_eq] using congrArg Complex.re (expect_eq x (B.M.cfc f))

private theorem recovered_expect (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    expect x (recover (MState.pure x) B hB).M =
      ∑ i, ratio (MState.pure x) B i * ‖(B.M.sqrt.mat *ᵥ x.vec) i‖^2 := by
  let d := ratio (MState.pure x) B
  let S := B.M.sqrt.mat
  let y := S *ᵥ x.vec
  have e := expect_eq x (recover (MState.pure x) B hB).M
  rw [recover, HermitianMat.conj_apply_mat, HermitianMat.conjTranspose_mat, HermitianMat.diagonal_mat] at e
  change (expect x (recover (MState.pure x) B hB).M : ℂ) =
    star x.vec ⬝ᵥ ((S * Matrix.diagonal (fun i ↦ (d i : ℂ)) * S) *ᵥ x.vec) at e
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at e
  have hs : star x.vec ᵥ* S = star y := by
    rw [Matrix.star_mulVec]
    exact congrArg _ B.M.sqrt.H.eq.symm
  rw [hs] at e
  have h := congrArg Complex.re e
  change expect x (recover (MState.pure x) B hB).M = ∑ i, d i * ‖y i‖^2
  rw [Complex.ofReal_re] at h
  rw [h, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change (conj (y i) * ((d i : ℂ) * y i)).re = _
  rw [mul_left_comm, mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  rfl

/-- The root fidelity inside `Good` is strictly positive, including at the poles. -/
theorem fidelity_recover_pos (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    0 < (MState.pure x).fidelity (recover (MState.pure x) B hB) := by
  let y := B.M.sqrt.mat *ᵥ x.vec
  have he := expect_pos_of_posDef x B.M.sqrt (HermitianMat.sqrt_posDef hB)
  obtain ⟨i,hx,hy⟩ : ∃ i, x i ≠ 0 ∧ y i ≠ 0 := by
    by_contra! h
    have hz : star x.vec ⬝ᵥ y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : x i = 0
      · simp [Pi.star_apply, ← Ket.coe_fun_eq, hi]
      · simp [h i hi]
    rw [← expect_eq, Complex.ofReal_eq_zero] at hz
    exact he.ne' hz
  have hsq := fidelity_pure_sq x (recover (MState.pure x) B hB)
  rw [recovered_expect] at hsq
  have hpos : 0 < ∑ j, ratio (MState.pure x) B j * ‖y j‖^2 := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (div_nonneg (weight_nonneg _ _) (weight_nonneg _ _)) (sq_nonneg _)
    · refine ⟨i, Finset.mem_univ _, mul_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hy))⟩
      simpa only [ratio, pure_weight] using
        div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (weight_pos B hB i)
  rw [← hsq] at hpos
  nlinarith [MState.fidelity_ge_zero (MState.pure x) (recover (MState.pure x) B hB)]

/-- On the region where the Margenau–Hill weights are nonnegative, they form an
ordinary joint law. Jensen's inequality for its logarithm implies the Petz bound. -/
theorem good_of_margenauHill (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hq : ∀ i j, 0 ≤ margenauHill x B i j) : Good x B hB := by
  by_cases hx : ∀ i, x i ≠ 0
  swap
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    apply good_hemisphere
    fin_cases i <;> simp_all
  let d := ratio (MState.pure x) B
  let l := B.M.H.eigenvalues
  let q (k : Qubit × Qubit) := margenauHill x B k.1 k.2
  let v (k : Qubit × Qubit) := Real.sqrt (d k.1) * Real.sqrt (l k.2)
  let m := ∑ k, q k * v k
  have hd (i : Qubit) : 0 < d i := by
    unfold d ratio
    rw [pure_weight]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hx i))) (weight_pos B hB i)
  have hl (j : Qubit) : 0 < l j := hB.eigenvalues_pos j
  have hv (k : Qubit × Qubit) : 0 < v k :=
    mul_pos (Real.sqrt_pos.mpr (hd _)) (Real.sqrt_pos.mpr (hl _))
  have hsum : ∑ k, q k = 1 := by
    simp only [q, Fintype.sum_prod_type, margenauHill_row, weight_sum]
  obtain ⟨k,hk⟩ : ∃ k, 0 < q k := by
    by_contra! hz
    have e : ∑ k, q k ≤ 0 := Finset.sum_nonpos (fun k _ ↦ hz k)
    linarith
  have hm : 0 < m := Finset.sum_pos' (fun k _ ↦ mul_nonneg (hq _ _) (hv k).le)
    ⟨k,Finset.mem_univ _,mul_pos hk (hv k)⟩
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun k _ ↦ hq k.1 k.2)
    hsum (fun k _ ↦ hv k)
  change ∑ k, q k * Real.log (v k) ≤ Real.log m at hj
  let y := B.M.sqrt.mat *ᵥ x.vec
  have he : m = ∑ i, Real.sqrt (d i) * (conj (x i) * y i).re := by
    simp only [m, Fintype.sum_prod_type, q, v]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (conj (x i)*y i).re = _ from row_cfc x B Real.sqrt i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hab : m ≤ ∑ i, ‖x i‖ * (Real.sqrt (d i) * ‖y i‖) := by
    rw [he]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm (conj (x i)*y i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖)
    (fun i ↦ Real.sqrt (d i)*‖y i‖)
  rw [show ∑ i, ‖x i‖^2 = 1 from x.normalized', one_mul] at hcs
  simp only [mul_pow, Real.sq_sqrt (hd _).le] at hcs
  have hsq : m^2 ≤ expect x (recover (MState.pure x) B hB).M := by
    rw [recovered_expect]
    exact (pow_le_pow_left₀ hm.le hab 2).trans hcs
  have hlog := Real.log_le_log (sq_pos_of_pos hm) hsq
  rw [Real.log_pow] at hlog
  have cost : 2*(∑ k, q k * Real.log (v k)) =
      expect x B.M.log + ∑ i, weight (MState.pure x) i * Real.log (d i) := by
    rw [HermitianMat.log, expect_cfc, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← margenauHill_row x B i, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [q, v, Real.log_mul (Real.sqrt_pos.mpr (hd _)).ne' (Real.sqrt_pos.mpr (hl _)).ne',
      Real.log_sqrt (hd _).le, Real.log_sqrt (hl _).le]
    dsimp [l]
    ring
  apply (good_iff_slack x B hB).mpr
  unfold slack
  change 0 ≤ Real.log (expect x (recover (MState.pure x) B hB).M) - expect x B.M.log -
    ∑ i, weight (MState.pure x) i * Real.log (d i)
  norm_num only [Nat.cast_ofNat] at hlog
  exact sub_nonneg.mpr (le_sub_iff_add_le.mpr (by
    rw [add_comm, ← cost]
    exact (mul_le_mul_of_nonneg_left hj (by norm_num : 0 ≤ (2 : ℝ))).trans hlog))

end PetzPinching
