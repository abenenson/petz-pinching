import PetzPinching.AreaFormula
import PetzPinching.CapScalar

/-! # A good polar cap and a uniform bound on the good fraction

Work in the real nonnegative gauge and suppose the diagonal of the reference is heavier at
`e₀`, so `B₀₀ ≥ B₁₁`. Two estimates on a latitude `p = |x₀|²` hold for every such reference:

* `latitudeSlack_neg_one_ge`: for `1/2 < p < 1` the slack at the antipodal phase is at least
  `antipodalBound p = (1 - p) log (p / (1 - p)) + log p`;
* `latitudeSlack_zero_ge`: for `0 < p < 1` and every faithful reference the slack at the boundary phase is at
  least `boundaryBound p = H(p) + log (p² + (1 - p)²)`, the slack of a diagonal reference.

The first is nonnegative for `p ≥ 19/25`, so the polar cap `|x₀|² ≥ 19/25` is good
(`good_cap`). With the good hemisphere this gives a good fraction of at least `31/50` for
every faithful reference (`goodFraction_ge`). Concavity in the phase cosine interpolates
the two estimates on the remaining northern latitudes (`latitudeSlack_ge_chord`).
-/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

/-- Universal lower bound for the antipodal slack on a latitude `p > 1/2`. -/
def antipodalBound (p : ℝ) : ℝ := (1 - p) * Real.log (p / (1 - p)) + Real.log p

/-- Slack of a diagonal reference: Shannon entropy minus collision entropy of `(p, 1 - p)`. -/
def boundaryBound (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) + Real.log (p ^ 2 + (1 - p) ^ 2)

/-- On a two-point spectrum a monotone function acts as an affine map with nonnegative slope
that interpolates the function at both eigenvalues. -/
theorem cfc_affine_interp (T : QubitObservable) (f : ℝ → ℝ)
    (hf : ∀ i j, T.H.eigenvalues i ≤ T.H.eigenvalues j →
      f (T.H.eigenvalues i) ≤ f (T.H.eigenvalues j)) :
    ∃ a b : ℝ, 0 ≤ a ∧ (∀ i, a * T.H.eigenvalues i + b = f (T.H.eigenvalues i)) ∧
      T.cfc f = a • T + b • 1 := by
  let v := T.H.eigenvalues
  obtain ⟨a, b, ha, hab⟩ : ∃ a b : ℝ, 0 ≤ a ∧ ∀ i, f (v i) = a * v i + b := by
    by_cases h : v 0 = v 1
    · exact ⟨0, f (v 1), le_rfl, fun i ↦ by fin_cases i <;> simp [h]⟩
    · let a := (f (v 0) - f (v 1)) / (v 0 - v 1)
      refine ⟨a, f (v 1) - a * v 1, ?_, ?_⟩
      · rcases lt_or_gt_of_ne h with h' | h'
        · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf 0 1 h'.le)) (sub_nonpos.mpr h'.le)
        · exact div_nonneg (sub_nonneg.mpr (hf 1 0 h'.le)) (sub_nonneg.mpr h'.le)
      · intro i
        fin_cases i
        · change f (v 0) = a * v 0 + (f (v 1) - a * v 1)
          dsimp [a]
          field_simp [sub_ne_zero.mpr h]
          ring
        · change f (v 1) = a * v 1 + (f (v 1) - a * v 1)
          ring
  refine ⟨a, b, ha, fun i ↦ (hab i).symm, ?_⟩
  calc
    T.cfc f = T.cfc (fun t ↦ a * t + b) := by
      apply HermitianMat.cfc_congr
      intro t ht
      rw [T.H.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hab i
    _ = a • T + b • 1 := by
      rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const_mul_id, HermitianMat.cfc_const]

/-- Entries of an affine function of a qubit observable. -/
theorem affine_entries (T : QubitObservable) (a b : ℝ) :
    ((a • T + b • (1 : QubitObservable)).mat 0 0).re = a * (T.mat 0 0).re + b ∧
    ((a • T + b • (1 : QubitObservable)).mat 1 1).re = a * (T.mat 1 1).re + b ∧
    ((a • T + b • (1 : QubitObservable)).mat 0 1).re = a * (T.mat 0 1).re := by
  refine ⟨?_, ?_, ?_⟩
  · change (a • T.mat 0 0 + b • (1 : Matrix Qubit Qubit ℂ) 0 0).re = _
    simp [Complex.real_smul, -HermitianMat.mat_apply]
  · change (a • T.mat 1 1 + b • (1 : Matrix Qubit Qubit ℂ) 1 1).re = _
    simp [Complex.real_smul, -HermitianMat.mat_apply]
  · change (a • T.mat 0 1 + b • (1 : Matrix Qubit Qubit ℂ) 0 1).re = _
    simp [Complex.real_smul, -HermitianMat.mat_apply]

/-- Trace and determinant of a real symmetric qubit state through its two eigenvalues. -/
theorem eigenvalues_trace_det (B : QubitState) (h : (B.m 0 1).im = 0) :
    B.M.H.eigenvalues 0 + B.M.H.eigenvalues 1 = weight B 0 + weight B 1 ∧
    B.M.H.eigenvalues 0 * B.M.H.eigenvalues 1 =
      weight B 0 * weight B 1 - (B.m 0 1).re ^ 2 := by
  have hsym : B.M.mat = sym (weight B 0) (weight B 1) (B.m 0 1).re := eq_sym B.M h
  constructor
  · have ht := B.M.H.trace_eq_sum_eigenvalues
    rw [congrArg Matrix.trace hsym, Fin.sum_univ_two] at ht
    have e : (sym (weight B 0) (weight B 1) (B.m 0 1).re).trace =
        ((weight B 0 + weight B 1 : ℝ) : ℂ) := by
      simp [sym, Matrix.trace_fin_two]
    rw [e] at ht
    exact Complex.ofReal_injective (by simpa using ht.symm)
  · have hd := B.M.H.det_eq_prod_eigenvalues
    rw [congrArg Matrix.det hsym, Fin.prod_univ_two] at hd
    have e : (sym (weight B 0) (weight B 1) (B.m 0 1).re).det =
        ((weight B 0 * weight B 1 - (B.m 0 1).re ^ 2 : ℝ) : ℂ) := by
      simp [sym, Matrix.det_fin_two]
      ring
    rw [e] at hd
    exact Complex.ofReal_injective (by simpa using hd.symm)

/-- The recovered overlap at the antipodal phase, in the entries of the square root. -/
theorem overlap_neg_one (B : QubitState) {a b c p : ℝ}
    (hS : B.M.sqrt.mat = sym a b c) (hp : p ∈ Set.Icc 0 1) :
    quadratic (recoveryAt B p) p (-1) =
      (p / weight B 0) * (a * Real.sqrt p - c * Real.sqrt (1-p))^2 +
      ((1-p) / weight B 1) * (c * Real.sqrt p - b * Real.sqrt (1-p))^2 := by
  simp only [quadratic, recoveryAt, HermitianMat.conj_apply_mat,
    HermitianMat.diagonal_mat, hS, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [sym, probs, Matrix.diagonal, -Complex.ofReal_div]
  ring_nf
  simp [Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  ring

/-- The scalar data of a faithful reference in the real nonnegative gauge: eigenvalues,
affine coefficients of the square root and of the logarithm, and the resulting entries. -/
theorem real_gauge_data (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1) :
    ∃ v w as bs al bl : ℝ, 0 < v ∧ 0 < w ∧ v + w = weight B 0 + weight B 1 ∧
      v * w = weight B 0 * weight B 1 - (B.m 0 1).re ^ 2 ∧ 0 ≤ al ∧
      as * v + bs = Real.sqrt v ∧ as * w + bs = Real.sqrt w ∧
      al * v + bl = Real.log v ∧ al * w + bl = Real.log w ∧
      B.M.sqrt.mat = sym (as * weight B 0 + bs) (as * weight B 1 + bs) (as * (B.m 0 1).re) ∧
      (B.M.log.mat 0 0).re = al * weight B 0 + bl ∧
      (B.M.log.mat 1 1).re = al * weight B 1 + bl ∧
      (B.M.log.mat 0 1).re = al * (B.m 0 1).re := by
  have hgi : (B.m 0 1).im = 0 := (Complex.nonneg_iff.mp hg).2.symm
  obtain ⟨htr, hdet⟩ := eigenvalues_trace_det B hgi
  obtain ⟨as, bs, -, hsI, hS⟩ := cfc_affine_interp B.M Real.sqrt
    (fun i j h ↦ Real.sqrt_le_sqrt h)
  obtain ⟨al, bl, hal, hlI, hK⟩ := cfc_affine_interp B.M Real.log
    (fun i j h ↦ Real.log_le_log (hB.eigenvalues_pos i) h)
  obtain ⟨s00, s11, s01⟩ := affine_entries B.M as bs
  obtain ⟨k00, k11, k01⟩ := affine_entries B.M al bl
  rw [← hS] at s00 s11 s01
  rw [← hK] at k00 k11 k01
  have hsym : B.M.sqrt.mat = sym ((B.M.cfc Real.sqrt).mat 0 0).re
      ((B.M.cfc Real.sqrt).mat 1 1).re ((B.M.cfc Real.sqrt).mat 0 1).re :=
    eq_sym B.M.sqrt (cfc_offDiag_real B.M Real.sqrt hgi)
  rw [s00, s11, s01] at hsym
  exact ⟨_, _, as, bs, al, bl, hB.eigenvalues_pos 0, hB.eigenvalues_pos 1, htr, hdet, hal,
    hsI 0, hsI 1, hlI 0, hlI 1, hsym, k00, k11, k01⟩

/-- **Antipodal estimate.** On a latitude nearer to the heavier diagonal entry `e₀`, the slack
at the antipodal phase is at least `antipodalBound p`, uniformly in the reference. -/
theorem latitudeSlack_neg_one_ge (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 1 ≤ weight B 0) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    antipodalBound p ≤ latitudeSlack B p (-1) := by
  obtain ⟨v, w, as, bs, al, bl, hv, hw, htr, hdet, hal, hsv, hsw, hlv, hlw, hsym, k00, k11, k01⟩ :=
    real_gauge_data B hB hg
  have key := cap_scalar hv hw htr hdet hd (weight_pos B hB 1) (Complex.nonneg_iff.mp hg).1
    hp hp1 hal hsv hsw hlv hlw
  unfold latitudeSlack antipodalBound
  rw [overlap_neg_one B hsym ⟨by linarith, hp1.le⟩]
  simp only [quadratic, Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one,
    k00, k11, k01]
  linarith [key]

/-- The mirror image: latitudes nearer to `e₁` when that diagonal entry is the heavier one. -/
theorem latitudeSlack_neg_one_ge_south (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 0 ≤ weight B 1) {p : ℝ} (hp : 0 < p) (hp1 : p < 1 / 2) :
    antipodalBound (1 - p) ≤ latitudeSlack B p (-1) := by
  obtain ⟨v, w, as, bs, al, bl, hv, hw, htr, hdet, hal, hsv, hsw, hlv, hlw, hsym, k00, k11, k01⟩ :=
    real_gauge_data B hB hg
  have key := cap_scalar_south hv hw htr hdet hd (weight_pos B hB 0)
    (Complex.nonneg_iff.mp hg).1 hp hp1 hal hsv hsw hlv hlw
  unfold latitudeSlack antipodalBound
  rw [overlap_neg_one B hsym ⟨hp.le, by linarith⟩, sub_sub_cancel]
  simp only [quadratic, Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one,
    k00, k11, k01]
  linarith [key]

/-- Positivity of the diagonal of the square root, and the two diagonal entries of its
square. -/
theorem sqrt_sq_entries (B : QubitState) (hB : B.m.PosDef) {a b c : ℝ}
    (hS : B.M.sqrt.mat = sym a b c) :
    0 < a ∧ 0 < b ∧ a ^ 2 + c ^ 2 = weight B 0 ∧ b ^ 2 + c ^ 2 = weight B 1 := by
  have hs := HermitianMat.sqrt_posDef hB
  have ha := (Complex.pos_iff.mp (hs.diag_pos (i := 0))).1
  have hb := (Complex.pos_iff.mp (hs.diag_pos (i := 1))).1
  have e0 := congrArg (fun M : Matrix Qubit Qubit ℂ ↦ (M 0 0).re)
    (HermitianMat.sqrt_sq B.nonneg)
  have e1 := congrArg (fun M : Matrix Qubit Qubit ℂ ↦ (M 1 1).re)
    (HermitianMat.sqrt_sq B.nonneg)
  change ((B.M.sqrt.mat * B.M.sqrt.mat) 0 0).re = weight B 0 at e0
  change ((B.M.sqrt.mat * B.M.sqrt.mat) 1 1).re = weight B 1 at e1
  rw [hS] at ha hb e0 e1
  simp [sym, Matrix.mul_apply, Fin.sum_univ_two] at ha hb e0 e1
  exact ⟨ha, hb, by nlinarith only [e0], by nlinarith only [e1]⟩

/-- At phase cosine zero every faithful reference satisfies the diagonal-reference
slack bound, in any gauge. -/
theorem latitudeSlack_zero_ge (B : QubitState) (hB : B.m.PosDef)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : boundaryBound p ≤ latitudeSlack B p 0 := by
  rw [← latitudeSlack_realGauge_zero]
  generalize hC : realGauge B = C
  have hgi : (C.m 0 1).im = 0 := by rw [← hC, realGauge_entry, Complex.ofReal_im]
  have hpos : C.m.PosDef := hC ▸ realGauge_pos B hB
  have hsym := eq_sym C.M.sqrt (cfc_offDiag_real C.M Real.sqrt hgi)
  obtain ⟨ha, hb, h0, h1⟩ := sqrt_sq_entries C hpos hsym
  have hov := overlap_zero (p := p) C hsym
  have hk := log_quadratic_zero_le C hpos ⟨hp.le, hp1.le⟩
  have key := boundary_scalar ha hb h0 h1 hp hp1
  unfold latitudeSlack boundaryBound
  rw [hov]
  simp only [Fin.sum_univ_two, probs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.log_div hp.ne' (weight_pos C hpos 0).ne',
    Real.log_div (sub_pos.mpr hp1).ne' (weight_pos C hpos 1).ne']
  linarith

/-- **Interpolation of the two estimates.** On a northern latitude, every phase cosine
`z ∈ [-1, 0]` has slack at least the chord between the antipodal and boundary bounds. -/
theorem latitudeSlack_ge_chord (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 1 ≤ weight B 0) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 0) :
    (-z) * antipodalBound p + (1 + z) * boundaryBound p ≤ latitudeSlack B p z := by
  have e := (latitudeSlack_concave B hB hg p ⟨by linarith, hp1.le⟩).2
    (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ -z by linarith [hz.2]) (show 0 ≤ 1 + z by linarith [hz.1])
    (show -z + (1 + z) = 1 by ring)
  simp only [smul_eq_mul] at e
  rw [show -z * (-1) + (1 + z) * 0 = z by ring] at e
  have h1 := mul_le_mul_of_nonneg_left (latitudeSlack_neg_one_ge B hB hg hd hp hp1)
    (show 0 ≤ -z by linarith [hz.2])
  have h2 := mul_le_mul_of_nonneg_left (latitudeSlack_zero_ge B hB (by linarith) hp1)
    (show 0 ≤ 1 + z by linarith [hz.1])
  linarith

/-- A chord of the concave slack between the two real phases. -/
private theorem latitudeSlack_nonneg_of_ends (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : 0 ≤ latitudeSlack B p (-1))
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ latitudeSlack B p z := by
  have h1 := latitudeSlack_one_nonneg B hB hg p hp
  have e := (latitudeSlack_concave B hB hg p hp).2
    (show (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ (1 - z) / 2 by linarith [hz.2]) (show 0 ≤ (1 + z) / 2 by linarith [hz.1])
    (show (1 - z) / 2 + (1 + z) / 2 = 1 by ring)
  simp only [smul_eq_mul] at e
  rw [show (1 - z) / 2 * (-1) + (1 + z) / 2 * 1 = z by ring] at e
  have h2 := mul_nonneg (show 0 ≤ (1 - z) / 2 by linarith [hz.2]) hm
  have h3 := mul_nonneg (show 0 ≤ (1 + z) / 2 by linarith [hz.1]) h1
  linarith

/-- **The good polar cap.** In the real nonnegative gauge with `B₀₀ ≥ B₁₁`, every phase on
every latitude `p ≥ 19/25` has nonnegative slack. -/
theorem latitudeSlack_cap_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 1 ≤ weight B 0) {p : ℝ} (hp : p ∈ Set.Icc (19 / 25 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ latitudeSlack B p z := by
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  refine latitudeSlack_nonneg_of_ends B hB hg hp' ?_ hz
  rcases hp.2.eq_or_lt with rfl | hlt
  · have e : latitudeSlack B 1 (-1) = latitudeSlack B 1 1 := by simp [latitudeSlack, quadratic]
    rw [e]
    exact latitudeSlack_one_nonneg B hB hg 1 hp'
  · exact (capSlack_nonneg hp.1 hlt).trans (latitudeSlack_neg_one_ge B hB hg hd (by linarith [hp.1]) hlt)

/-- The mirrored cap `p ≤ 6/25` when `B₁₁ ≥ B₀₀`. -/
theorem latitudeSlack_south_cap_nonneg (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 0 ≤ weight B 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) (6 / 25))
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ latitudeSlack B p z := by
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  refine latitudeSlack_nonneg_of_ends B hB hg hp' ?_ hz
  rcases hp.1.eq_or_lt with rfl | hlt
  · have e : latitudeSlack B 0 (-1) = latitudeSlack B 0 1 := by simp [latitudeSlack, quadratic]
    rw [e]
    exact latitudeSlack_one_nonneg B hB hg 0 hp'
  · have h := capSlack_nonneg (show 19 / 25 ≤ 1 - p by linarith [hp.2])
      (show 1 - p < 1 by linarith)
    rw [sub_sub_cancel] at h
    have h' := latitudeSlack_neg_one_ge_south B hB hg hd hlt (by linarith [hp.2])
    unfold antipodalBound at h'
    rw [sub_sub_cancel] at h'
    exact h.trans h'

/-- The real nonnegative gauge keeps the diagonal of the reference. -/
theorem weight_realGauge (B : QubitState) : weight (realGauge B) = weight B :=
  weight_rephase _ _ B

/-- **The good polar cap, in every complex gauge.** If `B₀₀ ≥ B₁₁`, every pure state with
`|x₀|² ≥ 19/25` satisfies the ordinary Petz recovery inequality, whatever its phase. -/
theorem good_cap (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hd : weight B 1 ≤ weight B 0) (hx : 19 / 25 ≤ ‖x 0‖ ^ 2) : Good x B hB := by
  let a := (B.m 0 1).arg
  apply (good_rephase (phaseFactors a) (phaseFactors_norm a) x B hB).mp
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  have hd' : weight (realGauge B) 1 ≤ weight (realGauge B) 0 := by
    rw [weight_realGauge]
    exact hd
  obtain ⟨z, hz, hphase⟩ := exists_phase (rephaseKet (phaseFactors a) (phaseFactors_norm a) x)
  have hnorm : ‖rephaseKet (phaseFactors a) (phaseFactors_norm a) x 0‖ = ‖x 0‖ := by
    change ‖phaseFactors a 0 * x 0‖ = ‖x 0‖
    rw [norm_mul, phaseFactors_norm, one_mul]
  have hle : ‖x 0‖ ^ 2 ≤ 1 := by
    have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
    linarith [sq_nonneg ‖x 1‖]
  refine (good_iff_latitudeSlack _ (realGauge B) (realGauge_pos B hB) hg z hphase).mpr ?_
  rw [hnorm]
  exact latitudeSlack_cap_nonneg (realGauge B) (realGauge_pos B hB) hg hd' ⟨hx, hle⟩ hz

/-- The mirrored cap: if `B₁₁ ≥ B₀₀`, every pure state with `|x₀|² ≤ 6/25` is good. -/
theorem good_cap_south (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hd : weight B 0 ≤ weight B 1) (hx : ‖x 0‖ ^ 2 ≤ 6 / 25) : Good x B hB := by
  let a := (B.m 0 1).arg
  apply (good_rephase (phaseFactors a) (phaseFactors_norm a) x B hB).mp
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  have hd' : weight (realGauge B) 0 ≤ weight (realGauge B) 1 := by
    rw [weight_realGauge]
    exact hd
  obtain ⟨z, hz, hphase⟩ := exists_phase (rephaseKet (phaseFactors a) (phaseFactors_norm a) x)
  have hnorm : ‖rephaseKet (phaseFactors a) (phaseFactors_norm a) x 0‖ = ‖x 0‖ := by
    change ‖phaseFactors a 0 * x 0‖ = ‖x 0‖
    rw [norm_mul, phaseFactors_norm, one_mul]
  refine (good_iff_latitudeSlack _ (realGauge B) (realGauge_pos B hB) hg z hphase).mpr ?_
  rw [hnorm]
  exact latitudeSlack_south_cap_nonneg (realGauge B) (realGauge_pos B hB) hg hd' ⟨sq_nonneg _, hx⟩ hz

/-- A latitude whose antipodal phase is good is entirely good: its threshold is `-1`. -/
theorem phaseThreshold_eq_neg_one (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : 0 ≤ latitudeSlack B p (-1)) : phaseThreshold B p = -1 :=
  le_antisymm (csInf_le ⟨-1, fun _ hz ↦ hz.1.1⟩ ⟨⟨le_rfl, by norm_num⟩, h⟩)
    (phaseThreshold_mem B hB hg hp).1

/-- On a northern latitude the least good phase cosine is at most any `z ∈ [-1, 0]` at which
the chord between the two universal bounds is nonnegative. -/
theorem phaseThreshold_le_of_chord (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 1 ≤ weight B 0) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 0)
    (h : 0 ≤ (-z) * antipodalBound p + (1 + z) * boundaryBound p) :
    phaseThreshold B p ≤ z :=
  csInf_le ⟨-1, fun _ hw ↦ hw.1.1⟩
    ⟨⟨hz.1, hz.2.trans zero_le_one⟩, h.trans (latitudeSlack_ge_chord B hB hg hd hp hp1 hz)⟩

open Real MeasureTheory in
/-- **Uniform bound.** For every faithful qubit reference, at least `31/50` of the Bloch
sphere satisfies the ordinary Petz recovery inequality after diagonal pinching. -/
theorem goodFraction_ge (B : QubitState) (hB : B.m.PosDef) : 31 / 50 ≤ goodFraction B hB := by
  have hC : (realGauge B).m.PosDef := realGauge_pos B hB
  have hg : 0 ≤ (realGauge B).m 0 1 := by
    rw [realGauge_entry]
    exact_mod_cast norm_nonneg _
  have hint := intervalIntegrable_good_arc B hB
  have hhalf : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      1 / 2 ≤ arccos (phaseThreshold (realGauge B) p) / π := by
    intro p hp
    have ht := phaseThreshold_mem (realGauge B) hC hg hp
    have h : π / 2 ≤ arccos (phaseThreshold (realGauge B) p) := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos ht.2
    rw [le_div_iff₀ Real.pi_pos]
    linarith
  have hfull : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ latitudeSlack (realGauge B) p (-1) →
      1 ≤ arccos (phaseThreshold (realGauge B) p) / π := by
    intro p hp h
    rw [phaseThreshold_eq_neg_one (realGauge B) hC hg hp h, Real.arccos_neg_one,
      div_self Real.pi_ne_zero]
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [goodFraction_eq_integral]
  rcases le_total (weight B 1) (weight B 0) with hd | hd
  · have hd' : weight (realGauge B) 1 ≤ weight (realGauge B) 0 := by
      rw [weight_realGauge]
      exact hd
    have h1 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
        volume 0 (19 / 25) :=
      hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.mem_uIcc]; norm_num))
    have h2 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
        volume (19 / 25) 1 :=
      hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by simp))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 19 / 25)
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) h1
      (fun p hp ↦ hhalf p ⟨hp.1, by linarith [hp.2]⟩)
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (19 / 25 : ℝ) ≤ 1)
      (intervalIntegrable_const (c := (1 : ℝ))) h2
      (fun p hp ↦ hfull p ⟨by linarith [hp.1], hp.2⟩ (latitudeSlack_cap_nonneg (realGauge B) hC hg hd' hp hm1))
    rw [intervalIntegral.integral_const] at i1 i2
    simp only [smul_eq_mul] at i1 i2
    linarith
  · have hd' : weight (realGauge B) 0 ≤ weight (realGauge B) 1 := by
      rw [weight_realGauge]
      exact hd
    have h1 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
        volume 0 (6 / 25) :=
      hint.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.mem_uIcc]; norm_num))
    have h2 : IntervalIntegrable (fun p ↦ arccos (phaseThreshold (realGauge B) p) / π)
        volume (6 / 25) 1 :=
      hint.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by simp))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have i1 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 6 / 25)
      (intervalIntegrable_const (c := (1 : ℝ))) h1
      (fun p hp ↦ hfull p ⟨hp.1, by linarith [hp.2]⟩
        (latitudeSlack_south_cap_nonneg (realGauge B) hC hg hd' hp hm1))
    have i2 := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (6 / 25 : ℝ) ≤ 1)
      (intervalIntegrable_const (c := (1 / 2 : ℝ))) h2
      (fun p hp ↦ hhalf p ⟨by linarith [hp.1], hp.2⟩)
    rw [intervalIntegral.integral_const] at i1 i2
    simp only [smul_eq_mul] at i1 i2
    linarith

/-- In particular the uniform constant of the pinching problem is at least `3/5`. -/
theorem goodFraction_ge_three_fifths (B : QubitState) (hB : B.m.PosDef) :
    3 / 5 ≤ goodFraction B hB :=
  le_trans (by norm_num) (goodFraction_ge B hB)

end PetzPinching
