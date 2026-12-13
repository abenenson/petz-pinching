import PetzPinching.Aligned

/-! # The boundary phase, concavity, and the favorable half of every latitude -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- Recovered overlap at phase cosine zero in terms of the entries of the square root. -/
theorem overlap_zero (B : QubitState) {a b c p : ℝ}
    (hS : B.M.sqrt.mat = sym a b c) :
    quadratic (recoveryAt B p) p 0 =
      p * ((p / weight B 0) * a^2) + (1-p) * (((1-p) / weight B 1) * b^2) +
      (p * ((1-p) / weight B 1) + (1-p) * (p / weight B 0))*c^2 := by
  simp only [quadratic, recoveryAt, HermitianMat.conj_apply_mat,
    HermitianMat.diagonal_mat, hS, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, probs, Matrix.diagonal, -Complex.ofReal_div]
  ring

/-- Spectral Jensen bounds the log-reference expectation at phase cosine zero. -/
theorem log_quadratic_zero_le (B : QubitState) (hB : B.m.PosDef) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    quadratic B.M.log p 0 ≤ 2 * (p*Real.log (B.M.sqrt.mat 0 0).re +
      (1-p)*Real.log (B.M.sqrt.mat 1 1).re) := by
  have e (i : Qubit) := log_diagonal_le B.M.sqrt (HermitianMat.sqrt_posDef hB) i
  rw [log_eq_twice_log_sqrt B hB]
  simp only [quadratic, mul_zero, zero_mul, add_zero, HermitianMat.mat_smul, Matrix.smul_apply,
    Complex.smul_re, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (e 0) hp.1,
    mul_le_mul_of_nonneg_left (e 1) (sub_nonneg.mpr hp.2)]

private theorem interior_zero (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ latitudeSlack B p 0 ∧ (B.m 0 1 ≠ 0 → 0 < latitudeSlack B p 0) := by
  let S := B.M.sqrt
  let a := (S.mat 0 0).re
  let b := (S.mat 1 1).re
  let c := (S.mat 0 1).re
  let d := p / weight B 0
  let e := (1-p) / weight B 1
  have hs := HermitianMat.sqrt_posDef hB
  have ha : 0 < a := (Complex.pos_iff.mp hs.diag_pos).1
  have hb : 0 < b := (Complex.pos_iff.mp hs.diag_pos).1
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hS := eq_sym S hc.2.symm
  have hq := sub_pos.mpr hp.2
  have hd : 0 < d := div_pos hp.1 (weight_pos B hB 0)
  have he : 0 < e := div_pos hq (weight_pos B hB 1)
  let m := p*(d*a^2)+(1-p)*(e*b^2)
  have hm : 0 < m := add_pos (mul_pos hp.1 (mul_pos hd (sq_pos_of_pos ha)))
    (mul_pos hq (mul_pos he (sq_pos_of_pos hb)))
  have hj := log_mixture hp.1.le hq.le (show p+(1-p) = 1 by ring) hd he ha hb
  have hk := log_quadratic_zero_le B hB ⟨hp.1.le,hp.2.le⟩
  have hov := overlap_zero (p := p) B hS
  change quadratic (recoveryAt B p) p 0 = m + (p*e + (1-p)*d)*c^2 at hov
  have ht : 0 < p*e + (1-p)*d := add_pos (mul_pos hp.1 he) (mul_pos hq hd)
  unfold latitudeSlack
  rw [hov]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one]
  change p*Real.log d + (1-p)*Real.log e + 2*(p*Real.log a+(1-p)*Real.log b) ≤
    Real.log m at hj
  change quadratic B.M.log p 0 ≤ 2*(p*Real.log a+(1-p)*Real.log b) at hk
  constructor
  · have hl := Real.log_le_log hm (le_add_of_nonneg_right (mul_nonneg ht.le (sq_nonneg c)))
    linarith
  · intro hne
    have hc' : c ≠ 0 := by
      intro hz
      apply hne
      have eB := congrArg (fun T : Matrix Qubit Qubit ℂ ↦ T 0 1) (HermitianMat.sqrt_sq B.nonneg)
      change (S.mat * S.mat) 0 1 = B.m 0 1 at eB
      rw [← eB, hS]
      change (S 0 1).re = 0 at hz
      simp [sym, Matrix.mul_apply, Fin.sum_univ_two, hz]
    have hl := Real.log_lt_log hm (lt_add_of_pos_right m (mul_pos ht (sq_pos_of_ne_zero hc')))
    linarith

/-- The boundary phase is good over the whole closed latitude interval. -/
theorem latitudeSlack_zero_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) : 0 ≤ latitudeSlack B p 0 := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    simpa [latitudeSlack, quadratic] using latitudeSlack_one_nonneg B hB hg 0 hp
  rcases hp.2.eq_or_lt with h' | h'
  · subst p
    simpa [latitudeSlack, quadratic] using latitudeSlack_one_nonneg B hB hg 1 hp
  exact (interior_zero B hB hg p ⟨h,h'⟩).1

/-- On an interior latitude the boundary phase has positive slack for a nondiagonal reference. -/
theorem latitudeSlack_zero_pos_of_interior (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hne : B.m 0 1 ≠ 0) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) : 0 < latitudeSlack B p 0 :=
  (interior_zero B hB hg p hp).2 hne

private theorem quadratic_mix (T : QubitObservable) (p z w s t : ℝ) (hn : s+t = 1) :
    quadratic T p (s*z+t*w) = s*quadratic T p z + t*quadratic T p w := by
  unfold quadratic
  linear_combination -(p * (T.mat 0 0).re + (1-p) * (T.mat 1 1).re) * hn

private theorem quadratic_pos_end (T : QubitObservable) (hT : T.mat.PosDef)
    (ht : (T.mat 0 1).im = 0) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {z : ℝ} (hz : z = -1 ∨ z = 1) : 0 < quadratic T p z := by
  let v : Qubit → ℂ := ![Real.sqrt p, (z * Real.sqrt (1-p) : ℝ)]
  have hv : v ≠ 0 := by
    intro hh
    have e := congrFun hh 0
    change (Real.sqrt p : ℂ) = 0 at e
    exact (Real.sqrt_pos.mpr hp.1).ne' (Complex.ofReal_eq_zero.mp e)
  have he := (Complex.pos_iff.mp (hT.dotProduct_mulVec_pos hv)).1
  rw [eq_sym T ht] at he
  have hs := Real.sq_sqrt hp.1.le
  have hq := Real.sq_sqrt (sub_nonneg.mpr hp.2.le)
  rcases hz with rfl | rfl <;>
    norm_num [v, sym, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, -HermitianMat.mat_apply] at he <;> unfold quadratic <;> nlinarith only [he, hs, hq,
      congrArg (fun v : ℝ ↦ v * (T.mat 0 0).re) hs,
      congrArg (fun v : ℝ ↦ v * (T.mat 1 1).re) hq]

theorem recovery_quadratic_pos (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    0 < quadratic (recoveryAt B p) p z := by
  have hd : (HermitianMat.diagonal ℂ (fun i ↦ probs p i / weight B i)).mat.PosDef := by
    rw [HermitianMat.diagonal_mat, Matrix.posDef_diagonal_iff]
    intro i
    apply Complex.pos_iff.mpr
    refine ⟨div_pos ?_ (weight_pos B hB i), rfl⟩
    fin_cases i
    · exact hp.1
    · exact sub_pos.mpr hp.2
  have hR : (recoveryAt B p).mat.PosDef :=
    HermitianMat.conj_posDef hd (HermitianMat.sqrt_posDef hB).isUnit
  have hm := quadratic_pos_end _ hR (recoveryAt_offDiag_real B p hg) hp (Or.inl rfl)
  have hP := quadratic_pos_end _ hR (recoveryAt_offDiag_real B p hg) hp (Or.inr rfl)
  let s := (1-z)/2
  let t := (1+z)/2
  have hs : 0 ≤ s := by dsimp [s]; linarith [hz.2]
  have ht : 0 ≤ t := by dsimp [t]; linarith [hz.1]
  have hsum : s+t = 1 := by dsimp [s,t]; ring
  have hv : s*(-1)+t*1 = z := by dsimp [s,t]; ring
  rw [← hv, quadratic_mix _ _ _ _ _ _ hsum]
  rcases hs.eq_or_lt with h | h
  · rw [← h, zero_add] at hsum
    simpa [← h, hsum] using hP
  · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg ht hP.le)

/-- At fixed latitude the exact slack is concave on the entire interval of phase cosines. -/
theorem latitudeSlack_concave (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (latitudeSlack B p) := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    change ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun z ↦ latitudeSlack B _ z)
    simpa [latitudeSlack, quadratic] using
      (concaveOn_const (𝕜 := ℝ) (c := latitudeSlack B 0 0) (convex_Icc (-1 : ℝ) 1))
  rcases hp.2.eq_or_lt with h' | h'
  · subst p
    change ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun z ↦ latitudeSlack B _ z)
    simpa [latitudeSlack, quadratic] using
      (concaveOn_const (𝕜 := ℝ) (c := latitudeSlack B 1 0) (convex_Icc (-1 : ℝ) 1))
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy s t hs ht hn
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (recovery_quadratic_pos B hB hg ⟨h,h'⟩ hx)
    (recovery_quadratic_pos B hB hg ⟨h,h'⟩ hy) hs ht hn
  simp only [latitudeSlack, smul_eq_mul, quadratic_mix _ _ _ _ _ _ hn] at *
  nlinarith only [hlog, congrArg
    (fun v : ℝ ↦ v * ∑ i, probs p i * Real.log (probs p i / weight B i)) hn]

/-- Every phase cosine in the favorable half has nonnegative physical slack. -/
theorem latitudeSlack_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (z : ℝ) (hz : z ∈ Set.Icc 0 1) : 0 ≤ latitudeSlack B p z := by
  have e := (latitudeSlack_concave B hB hg p hp).2
    (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (sub_nonneg.mpr hz.2) hz.1 (show (1-z)+z=1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at e
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (latitudeSlack_zero_nonneg B hB hg p hp))
    (mul_nonneg hz.1 (latitudeSlack_one_nonneg B hB hg p hp))).trans e

/-- In the real nonnegative reference gauge, a nonnegative phase cross term suffices. -/
theorem good_gauge (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hx : 0 ≤ (conj (x 0) * x 1).re) : Good x B hB := by
  obtain ⟨z,hz,hphi⟩ := exists_phase x
  have hprod := mul_nonneg (norm_nonneg (x 0)) (norm_nonneg (x 1))
  rcases hprod.eq_or_lt with he | he
  · apply good_aligned x B hB hg
    change _ = ‖x 0‖ * ‖x 1‖ * 1
    rw [hphi, ← he, zero_mul, zero_mul]
  · apply (good_iff_latitudeSlack x B hB hg z hphi).mpr
    apply latitudeSlack_nonneg
    · exact hB
    · exact hg
    · have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
        simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
      exact ⟨sq_nonneg _, by linarith [sq_nonneg ‖x 1‖]⟩
    · rw [hphi] at hx
      exact ⟨nonneg_of_mul_nonneg_right hx he,hz.2⟩

end PetzPinching
