import PetzPinching.Coordinates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The aligned endpoint for ordinary Petz recovery -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- The scalar Jensen step after a positive diagonal majorant has been found. -/
theorem log_mixture {p q d e u v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : p+q = 1)
    (hd : 0 < d) (he : 0 < e) (hu : 0 < u) (hv : 0 < v) :
    p*Real.log d + q*Real.log e + 2*(p*Real.log u + q*Real.log v) ≤
      Real.log (p*(d*u^2) + q*(e*v^2)) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show d*u^2 ∈ Set.Ioi 0 by exact mul_pos hd (sq_pos_of_pos hu))
    (show e*v^2 ∈ Set.Ioi 0 by exact mul_pos he (sq_pos_of_pos hv)) hp hq hn
  simp only [smul_eq_mul, Real.log_mul hd.ne' (pow_ne_zero _ hu.ne'),
    Real.log_mul he.ne' (pow_ne_zero _ hv.ne'), Real.log_pow, Nat.cast_ofNat] at h
  linarith

private def aligned (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Ket Qubit where
  vec := ![(Real.sqrt p : ℂ), (Real.sqrt (1-p) : ℂ)]
  normalized' := by
    simp [Fin.sum_univ_two, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]

private theorem aligned_phase (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    HasPhase (aligned p hp) 1 := by
  simp [HasPhase, aligned, Ket.coe_fun_eq, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem aligned_expect (T : QubitObservable) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (h : (T.mat 0 1).im = 0) :
    expect (aligned p hp) T = quadratic T p 1 := by
  simpa [aligned, Ket.coe_fun_eq, Real.sq_sqrt hp.1] using
    expect_quadratic (aligned p hp) T 1 h (aligned_phase p hp)

/-- Evaluation at the aligned ket preserves the operator bound from the diagonal majorant. -/
private theorem log_majorant (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {u v : ℝ}
    (h : B.M.sqrt ≤ HermitianMat.diagonal ℂ ![u,v]) :
    quadratic B.M.log p 1 ≤ 2*(p*Real.log u + (1-p)*Real.log v) := by
  have ho := HermitianMat.log_mono (HermitianMat.sqrt_posDef hB) h
  have E := HermitianMat.inner_mono (MState.pure (aligned p hp)).nonneg ho
  change expect (aligned p hp) B.M.sqrt.log ≤
    expect (aligned p hp) (HermitianMat.diagonal ℂ ![u,v]).log at E
  have hdiag : (HermitianMat.diagonal ℂ ![u,v]).log =
      HermitianMat.diagonal ℂ (Real.log ∘ ![u,v]) := HermitianMat.cfc_diagonal ..
  rw [hdiag, aligned_expect (HermitianMat.diagonal ℂ (Real.log ∘ ![u,v])) hp
    (by simp [-HermitianMat.mat_apply, HermitianMat.diagonal_mat])] at E
  rw [← aligned_expect B.M.log hp (cfc_offDiag_real B.M Real.log (Complex.nonneg_iff.mp hg).2.symm),
    log_eq_twice_log_sqrt B hB, expect, HermitianMat.inner_smul_right]
  have e : quadratic (HermitianMat.diagonal ℂ (Real.log ∘ ![u,v])) p 1 =
      p*Real.log u + (1-p)*Real.log v := by simp [quadratic, -HermitianMat.mat_apply, HermitianMat.diagonal_mat]
  rw [e] at E
  exact mul_le_mul_of_nonneg_left E (by norm_num)

private theorem overlap_one (B : QubitState) {a b c p : ℝ}
    (hS : B.M.sqrt.mat = sym a b c) (hp : p ∈ Set.Icc 0 1) :
    quadratic (recoveryAt B p) p 1 =
      (p / weight B 0) * (a * Real.sqrt p + c * Real.sqrt (1-p))^2 +
      ((1-p) / weight B 1) * (c * Real.sqrt p + b * Real.sqrt (1-p))^2 := by
  simp only [quadratic, recoveryAt, HermitianMat.conj_apply_mat,
    HermitianMat.diagonal_mat, hS, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, probs, Matrix.diagonal, -Complex.ofReal_div]
  ring_nf
  simp [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  ring

/-- Nonnegative slack at the aligned endpoint for every faithful reference in the real nonnegative gauge. -/
theorem latitudeSlack_one_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) : 0 ≤ latitudeSlack B p 1 := by
  let S := B.M.sqrt
  let a := (S.mat 0 0).re
  let b := (S.mat 1 1).re
  let c := (S.mat 0 1).re
  have hS : S.mat.PosDef := HermitianMat.sqrt_posDef hB
  have ha : 0 < a := (Complex.pos_iff.mp hS.diag_pos).1
  have hb : 0 < b := (Complex.pos_iff.mp hS.diag_pos).1
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hs : S.mat = sym a b c := eq_sym S hc.2.symm
  have ho := overlap_one B hs hp
  unfold latitudeSlack
  rw [ho]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : p = 0
  · subst p
    have h := log_diagonal_le S hS 1
    have hlog : (B.M.log.mat 1 1).re = 2 * (S.log.mat 1 1).re := by
      rw [log_eq_twice_log_sqrt B hB]
      simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
      rfl
    simp [-HermitianMat.mat_apply, quadratic, Real.log_mul (inv_ne_zero (weight_pos B hB 1).ne')
      (pow_ne_zero _ hb.ne'), Real.log_pow, hlog]
    change _ ≤ Real.log b at h
    linarith
  by_cases h1 : p = 1
  · subst p
    have h := log_diagonal_le S hS 0
    have hlog : (B.M.log.mat 0 0).re = 2 * (S.log.mat 0 0).re := by
      rw [log_eq_twice_log_sqrt B hB]
      simp only [HermitianMat.mat_smul, Matrix.smul_apply, Complex.smul_re, smul_eq_mul]
      rfl
    simp [-HermitianMat.mat_apply, quadratic, Real.log_mul (inv_ne_zero (weight_pos B hB 0).ne')
      (pow_ne_zero _ ha.ne'), Real.log_pow, hlog]
    change _ ≤ Real.log a at h
    linarith
  let r := Real.sqrt p
  let s := Real.sqrt (1-p)
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne hp.1 (Ne.symm h0))
  have hq : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hp.2 h1)
  have ht : 0 < s := Real.sqrt_pos.mpr hq
  let u := a + c*s/r
  let v := b + c*r/s
  have hc' : 0 ≤ c := hc.1
  have hu : 0 < u := add_pos_of_pos_of_nonneg ha (by positivity)
  have hv : 0 < v := add_pos_of_pos_of_nonneg hb (by positivity)
  have hmaj := log_majorant B hB hg hp (le_diagonal_of_aligned S hs hc' hr ht)
  have hj := log_mixture hp.1 hq.le (show p + (1-p) = 1 by ring)
    (div_pos (lt_of_le_of_ne hp.1 (Ne.symm h0)) (weight_pos B hB 0))
    (div_pos hq (weight_pos B hB 1)) hu hv
  have hru : r*u = a*r+c*s := by dsimp [u]; field_simp
  have hsv : s*v = c*r+b*s := by dsimp [v]; field_simp; ring
  have heq : p * ((p / weight B 0) * u^2) + (1-p) * (((1-p)/weight B 1)*v^2) =
      (p/weight B 0)*(a*r+c*s)^2 + ((1-p)/weight B 1)*(c*r+b*s)^2 := by
    rw [← hru, ← hsv, mul_pow, mul_pow, show r^2 = p from Real.sq_sqrt hp.1,
      show s^2 = 1-p from Real.sq_sqrt hq.le]
    ring
  rw [heq] at hj
  linarith

/-- The physical good-state inequality holds for every aligned pure input, including the poles. -/
theorem good_aligned (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hg : 0 ≤ B.m 0 1) (hx : HasPhase x 1) : Good x B hB := by
  apply (good_iff_latitudeSlack x B hB hg 1 hx).mpr
  apply latitudeSlack_one_nonneg B hB hg
  refine ⟨sq_nonneg _, ?_⟩
  have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
  linarith [sq_nonneg ‖x 1‖]

end PetzPinching
