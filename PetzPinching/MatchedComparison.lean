import PetzPinching.Cap
import PetzPinching.MatchedConcavity

/-! # The matched limit law and the qubit slack -/

noncomputable section
open Set Real
open scoped ComplexOrder Matrix
namespace PetzPinching

/-- The real part of the upper square-root entry divided by the second diagonal entry.
Apply `realGauge` and order the basis first to identify this with `coupling`. -/
def matchedSigma (B : QubitState) : ℝ := (B.M.sqrt.mat 0 1).re / (B.M.sqrt.mat 1 1).re

private def secondOutcome (σ p z : ℝ) : ℝ :=
  (1-p) * (σ^2*p + (1-p) + 2*σ*√(p*(1-p))*z) / (1+σ^2)

/-- For `σ ≥ 0`, the limiting slack with parameter `ρ = σ²`, population `p` and phase cosine `z`.
At `z = 0` it depends only on `σ²` for every real `σ`. -/
def limitSlack (σ p z : ℝ) : ℝ :=
  -(p * log p + (1-p)*log (1-p)) + (1-p)*log (1+σ^2) +
    log (p^2 + secondOutcome σ p z)

private theorem normalized_overlap (B : QubitState) {a b c : ℝ}
    (hs : B.M.sqrt.mat = sym a b c) (ha : 0 < a) (hb : 0 < b)
    (h0 : a^2 + c^2 = weight B 0) (h1 : b^2 + c^2 = weight B 1)
    {p : ℝ} (hp : 0 ≤ p) (z : ℝ) :
    quadratic (recoveryAt B p) p z =
      p * (p + (c/a)^2*(1-p) + 2*(c/a)*√(p*(1-p))*z) / (1+(c/a)^2)
        + secondOutcome (c/b) p z := by
  simp only [quadratic, recoveryAt, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat,
    hs, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, probs, Matrix.diagonal, -Complex.ofReal_div]
  rw [← h0, ← h1, secondOutcome, Real.sqrt_mul hp]
  have hA : 0 < a^2+c^2 := by positivity
  have hB : 0 < b^2+c^2 := by positivity
  field_simp
  ring

private theorem secondOutcome_nonneg {σ p z : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 ≤ σ) (hz : -1 ≤ z) : 0 ≤ secondOutcome σ p z := by
  have hq := sub_pos.mpr hp.2
  have hp0 := hp.1
  have hr := Real.sqrt_nonneg (p*(1-p))
  have hsq := sq_nonneg (σ*√p - √(1-p))
  have e : σ^2*p + (1-p) - 2*σ*√(p*(1-p)) = (σ*√p-√(1-p))^2 := by
    rw [Real.sqrt_mul hp.1.le]
    ring_nf
    simp only [Real.sq_sqrt hp.1.le, Real.sq_sqrt hq.le]
    ring
  unfold secondOutcome
  apply div_nonneg _ (by positivity)
  apply mul_nonneg hq.le
  nlinarith [mul_nonneg (show 0 ≤ 2*σ*√(p*(1-p)) by positivity) (show 0 ≤ z+1 by linarith)]

/-- Concavity of the difference between the physical slack and the matched limit slack. -/
theorem matchedDifference_concave (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ latitudeSlack B p (-t) - limitSlack (matchedSigma B) p (-t)) := by
  let a := (B.M.sqrt.mat 0 0).re
  let b := (B.M.sqrt.mat 1 1).re
  let c := (B.M.sqrt.mat 0 1).re
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hs : B.M.sqrt.mat = sym a b c := eq_sym B.M.sqrt hc.2.symm
  obtain ⟨ha, hb, h0, h1⟩ := sqrt_sq_entries B hB hs
  let α := c/a
  let σ := c/b
  have hα : 0 ≤ α := div_nonneg hc.1 ha.le
  have hσ : 0 ≤ σ := div_nonneg hc.1 hb.le
  have hd := (HermitianMat.sqrt_posDef hB).det_pos
  rw [hs] at hd
  have hdet : 0 < a*b-c*c := by
    exact_mod_cast (show (0 : ℂ) < (a:ℂ)*b-(c:ℂ)*c by simpa [sym, Matrix.det_fin_two] using hd)
  have hprod : α*σ ≤ 1 := by
    dsimp [α, σ]
    rw [div_mul_div_comm, div_le_one (mul_pos ha hb)]
    linarith
  let q := 1-p
  let r := √(p*q)
  let X₀ := p*(p+α^2*q)/(1+α^2) + q*(σ^2*p+q)/(1+σ^2)
  let X₁ := 2*r*(p*α/(1+α^2)+q*σ/(1+σ^2))
  let Y₀ := p^2 + q*(σ^2*p+q)/(1+σ^2)
  let Y₁ := 2*r*(q*σ/(1+σ^2))
  have hX (t : ℝ) : quadratic (recoveryAt B p) p (-t) = X₀-X₁*t := by
    rw [normalized_overlap B hs ha hb h0 h1 hp.1.le]
    dsimp [X₀,X₁,secondOutcome,α,σ, q,r]
    ring
  have hY (t : ℝ) : p^2 + secondOutcome σ p (-t) = Y₀-Y₁*t := by
    dsimp [Y₀,Y₁,secondOutcome,q,r]
    ring
  have hx (t) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < X₀-X₁*t := by
    rw [← hX]
    exact recovery_quadratic_pos B hB hg hp ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hy (t) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < Y₀-Y₁*t := by
    rw [← hY]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.1)
      (secondOutcome_nonneg hp hσ (by linarith [ht.2]))
  have hq : 0 ≤ q := (sub_pos.mpr hp.2).le
  have hcros : Y₁*X₀ ≤ X₁*Y₀ := matched_cross hp.1 hp.2 hα hσ hprod
  let C₀ := -quadratic B.M.log p 0 - ∑ i, probs p i * log (probs p i / weight B i)
    + (p*log p + q*log q) - q*log (1+σ^2)
  let C₁ := 2*√p*√q*(B.M.log.mat 0 1).re
  have hconc := concaveOn_log_sub_log_affine (convex_Icc (0 : ℝ) 1) hx hy
    (show 0 ≤ Y₁ by dsimp [Y₁,r]; positivity) hcros (c₀ := C₀) (c₁ := C₁)
  convert hconc using 1
  funext t
  unfold latitudeSlack limitSlack
  rw [hX, show matchedSigma B = σ from rfl, hY]
  dsimp [C₀,C₁,quadratic,q]
  ring

/-- On the unfavorable half-latitude the matched slack difference is at least its
smaller endpoint value. -/
theorem matchedDifference_min_endpoints (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    min (latitudeSlack B p 0 - limitSlack (matchedSigma B) p 0)
        (latitudeSlack B p (-1) - limitSlack (matchedSigma B) p (-1)) ≤
      latitudeSlack B p (-t) - limitSlack (matchedSigma B) p (-t) := by
  simpa only [neg_zero] using min_endpoints_le (matchedDifference_concave B hB hg hp) ht

private theorem limitSlack_zero_le_latitudeSlack_real (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : limitSlack (matchedSigma B) p 0 ≤ latitudeSlack B p 0 := by
  let a := (B.M.sqrt.mat 0 0).re
  let b := (B.M.sqrt.mat 1 1).re
  let c := (B.M.sqrt.mat 0 1).re
  have hc := Complex.nonneg_iff.mp (sqrt_offDiag_nonneg B hB hg)
  have hs : B.M.sqrt.mat = sym a b c := eq_sym B.M.sqrt hc.2.symm
  obtain ⟨ha, hb, h0, h1⟩ := sqrt_sq_entries B hB hs
  let q := 1-p
  let α := c/a
  let σ := c/b
  let Q := secondOutcome σ p 0
  have hq : 0 < q := sub_pos.mpr hp.2
  have hp0 := hp.1
  have hQ : 0 ≤ Q := secondOutcome_nonneg hp (div_nonneg hc.1 hb.le) (by norm_num)
  have hpos : 0 < p^2+Q := by positivity
  have hnum : 0 < p*(p+α^2*q)/(1+α^2)+Q := by positivity
  have hscalar := bprime (α := α) hp.1.le hp.2.le hQ hpos
  change 0 ≤ log ((p*(p+α^2*q)/(1+α^2)+Q)/(p^2+Q)) + p*log (1+α^2) at hscalar
  rw [Real.log_div hnum.ne' hpos.ne'] at hscalar
  have logs (x : ℝ) (hx : 0 < x) :
      log (x^2+c^2) = 2*log x + log (1+(c/x)^2) := by
    rw [show x^2+c^2 = x^2*(1+(c/x)^2) by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hk := log_quadratic_zero_le B hB ⟨hp.1.le,hp.2.le⟩
  change quadratic B.M.log p 0 ≤ 2*(p*log a + q*log b) at hk
  have hov := normalized_overlap B hs ha hb h0 h1 hp.1.le 0
  simp only [mul_zero, add_zero] at hov
  change quadratic (recoveryAt B p) p 0 = p*(p+α^2*q)/(1+α^2)+Q at hov
  unfold latitudeSlack
  rw [hov]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.log_div hp.1.ne' (weight_pos B hB 0).ne',
      Real.log_div hq.ne' (weight_pos B hB 1).ne', ← h0, ← h1, logs a ha, logs b hb]
  change -(p*log p + q*log q) + q*log (1+σ^2) + log (p^2+Q) ≤
    log (p*(p+α^2*q)/(1+α^2)+Q) - quadratic B.M.log p 0 -
      (p*(log p-(2*log a+log (1+α^2)))+q*(log q-(2*log b+log (1+σ^2))))
  linarith only [hk, hscalar]

/-- At the boundary the limiting slack increases with the squared coupling. -/
private theorem limitSlack_zero_mono {p σ τ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hστ : σ^2 ≤ τ^2) :
    limitSlack σ p 0 ≤ limitSlack τ p 0 := by
  let A := p^2 + (1-p)^2
  have hA : 0 < A := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.1) (sq_nonneg _)
  have hA1 : A ≤ 1 := by dsimp [A]; nlinarith [mul_nonneg hp.1.le (sub_pos.mpr hp.2).le]
  let f := fun ρ : ℝ ↦ log (A+ρ*p) - p*log (1+ρ)
  have hd (ρ : ℝ) (hρ : 0 ≤ ρ) :
      HasDerivAt f (p/(A+ρ*p) - p*(1/(1+ρ))) ρ := by
    have ha : HasDerivAt (fun r ↦ A+r*p) p ρ := by
      simpa using ((hasDerivAt_id ρ).mul_const p).const_add A
    have hb : HasDerivAt (fun r : ℝ ↦ 1+r) 1 ρ := (hasDerivAt_id ρ).const_add 1
    exact (ha.log (add_pos_of_pos_of_nonneg hA (mul_nonneg hρ hp.1.le)).ne').sub
      ((hb.log (by linarith)).const_mul p)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    have hr0 : 0 ≤ r := interior_subset hr
    rw [(hd r hr0).deriv, sub_nonneg, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left hp.1.le
      (add_pos_of_pos_of_nonneg hA (mul_nonneg hr0 hp.1.le))
      (add_le_add hA1 (mul_le_of_le_one_right hr0 hp.2.le))
  have form (x : ℝ) : limitSlack x p 0 = -(p*log p+(1-p)*log (1-p)) + f (x^2) := by
    have h1 : 0 < 1+x^2 := by positivity
    have h2 : 0 < A+x^2*p := add_pos_of_pos_of_nonneg hA (mul_nonneg (sq_nonneg _) hp.1.le)
    have e : p^2 + secondOutcome x p 0 = (A+x^2*p)/(1+x^2) := by
      unfold secondOutcome A
      field_simp
      ring
    simp only [limitSlack, e, Real.log_div h2.ne' h1.ne', f]
    ring
  rw [form, form]
  exact add_le_add le_rfl (hm (sq_nonneg σ) (sq_nonneg τ) hστ)

/-- The matched boundary estimate for a faithful reference in any diagonal gauge. -/
theorem limitSlack_zero_le_latitudeSlack (B : QubitState) (hB : B.m.PosDef)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : limitSlack (matchedSigma B) p 0 ≤ latitudeSlack B p 0 := by
  let C := realGauge B
  have hC := realGauge_pos B hB
  have hg : 0 ≤ C.m 0 1 := by simp [C, realGauge_entry]
  have re_eq_norm {x : ℂ} (hx : 0 ≤ x) : x.re = ‖x‖ :=
    congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hx)
  have hoff : (C.M.sqrt.mat 0 1).re = ‖B.M.sqrt.mat 0 1‖ :=
    (re_eq_norm (sqrt_offDiag_nonneg C hC hg)).trans (norm_sqrt_realGauge_entry B 0 1)
  have hdiag : (C.M.sqrt.mat 1 1).re = (B.M.sqrt.mat 1 1).re := by
    rw [re_eq_norm (HermitianMat.sqrt_posDef hC).diag_pos.le, norm_sqrt_realGauge_entry,
      re_eq_norm (HermitianMat.sqrt_posDef hB).diag_pos.le]
  have hs : (matchedSigma B)^2 ≤ (matchedSigma C)^2 := by
    simp only [matchedSigma, hoff, hdiag, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact sq_le_sq.mpr (by simpa using Complex.abs_re_le_norm (B.M.sqrt.mat 0 1))
  exact (limitSlack_zero_mono hp hs).trans
    ((limitSlack_zero_le_latitudeSlack_real C hC hg hp).trans_eq (latitudeSlack_realGauge_zero B p))

end PetzPinching
