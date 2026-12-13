import PetzPinching.Hemisphere
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Gauge-invariant good-state hemisphere -/

noncomputable section
open scoped Matrix ComplexOrder InnerProductSpace RealInnerProductSpace
open ComplexConjugate
namespace PetzPinching

private def basisUnitary (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
    Matrix.unitaryGroup Qubit ℂ :=
  ⟨Matrix.diagonal v, by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> funext i <;>
      simp [Pi.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv,
        mul_comm]⟩

/-- Multiply each computational-basis amplitude by its specified unit phase. -/
def rephaseKet (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) (x : Ket Qubit) : Ket Qubit where
  vec i := v i * x i
  normalized' := by simpa only [norm_mul, hv, one_mul, Ket.coe_fun_eq] using x.normalized'

private def rephaseState (U : Matrix.unitaryGroup Qubit ℂ) (B : QubitState) : QubitState where
  M := B.M.conj U.val
  nonneg := HermitianMat.conj_nonneg _ B.nonneg
  tr := (HermitianMat.trace_conj_unitary B.M U).trans B.tr

private theorem rephase_posDef (U : Matrix.unitaryGroup Qubit ℂ) (B : QubitState) (hB : B.m.PosDef) :
    (rephaseState U B).m.PosDef :=
  HermitianMat.conj_posDef hB Unitary.isUnit_coe

private theorem entry_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (T : QubitObservable) (i j : Qubit) :
    (T.conj (basisUnitary v hv).val).mat i j = v i * T.mat i j * conj (v j) := by
  simp only [HermitianMat.conj_apply_mat, basisUnitary, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

/-- Conjugating a state by diagonal phases preserves its pinching probabilities. -/
theorem weight_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) (A : QubitState) :
    weight (rephaseState (basisUnitary v hv) A) = weight A := by
  funext i
  change ((A.M.conj (basisUnitary v hv).val).mat i i).re = _
  rw [entry_rephase]
  have e : v i * conj (v i) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
  rw [mul_right_comm, e, one_mul]
  rfl

private theorem pure_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) (x : Ket Qubit) :
    MState.pure (rephaseKet v hv x) = rephaseState (basisUnitary v hv) (MState.pure x) := by
  apply MState.ext_m
  ext i j : 1
  change v i * x i * conj (v j * x j) = ((MState.pure x).M.conj _).mat i j
  rw [entry_rephase, map_mul]
  change _ = v i * (x i * conj (x j)) * conj (v j)
  ring

private theorem diag_fixed (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) (d : Qubit → ℝ) :
    (HermitianMat.diagonal ℂ d).conj (basisUnitary v hv).val = HermitianMat.diagonal ℂ d := by
  apply HermitianMat.ext
  ext i j : 1
  rw [entry_rephase, HermitianMat.diagonal_mat]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    simp
  · simp [Matrix.diagonal, h]

private theorem sandwich_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (B : QubitState) (d : Qubit → ℝ) :
    let U := basisUnitary v hv
    let D := HermitianMat.diagonal ℂ d
    D.conj (B.M.conj U.val).sqrt.mat = (D.conj B.M.sqrt.mat).conj U.val := by
  let U := basisUnitary v hv
  let D := HermitianMat.diagonal ℂ d
  let S := B.M.sqrt
  change D.conj (B.M.conj U.val).sqrt.mat = (D.conj S.mat).conj U.val
  rw [HermitianMat.sqrt, HermitianMat.cfc_conj_unitary, HermitianMat.conj_apply_mat]
  change D.conj (U.val * S.mat * U.valᴴ) = _
  conv_lhs => rw [← show D.conj U.val = D from diag_fixed v hv _]
  rw [HermitianMat.conj_conj, HermitianMat.conj_conj, Matrix.mul_assoc _ U.valᴴ,
    show U.valᴴ * U.val = 1 from U.2.1, Matrix.mul_one]

private theorem recovery_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1) (A B : QubitState)
    (hB : B.m.PosDef) :
    let U := basisUnitary v hv
    (recover (rephaseState U A) (rephaseState U B) (rephase_posDef U B hB)).M =
      (recover A B hB).M.conj U.val := by
  let U := basisUnitary v hv
  let D := HermitianMat.diagonal ℂ (ratio A B)
  let S := B.M.sqrt
  have dr : ratio (rephaseState U A) (rephaseState U B) = ratio A B := by
    funext i
    simp only [ratio, U, weight_rephase]
  change (HermitianMat.diagonal ℂ _).conj (B.M.conj U.val).sqrt.mat =
    (D.conj S.mat).conj U.val
  rw [dr]
  exact sandwich_rephase v hv B _

/-- Simultaneous diagonal rephasing of the input and reference preserves goodness. -/
theorem good_rephase (v : Qubit → ℂ) (hv : ∀ i, ‖v i‖ = 1)
    (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    let U := basisUnitary v hv
    Good (rephaseKet v hv x) (rephaseState U B) (rephase_posDef U B hB) ↔ Good x B hB := by
  dsimp only
  rw [good_iff_slack, good_iff_slack]
  apply iff_of_eq
  congr 1
  unfold slack expect
  dsimp only
  rw [pure_rephase, recovery_rephase v hv (MState.pure x) B hB]
  let U := basisUnitary v hv
  have e : (rephaseState U B).M.log = B.M.log.conj U.val :=
    HermitianMat.cfc_conj_unitary B.M Real.log U
  rw [e]
  change Real.log ⟪(MState.pure x).M.conj U.val, _⟫_ℝ -
    ⟪(MState.pure x).M.conj U.val, B.M.log.conj U.val⟫_ℝ - _ = _
  simp only [HermitianMat.inner_conj_unitary, ratio, weight_rephase, U]

/-- The favorable closed hemisphere for ordinary Petz recovery after diagonal pinching.
Here `B.m 0 1` is the entry ⟨e₀, B e₁⟩. -/
theorem good_hemisphere (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef)
    (hx : 0 ≤ (conj (x 0) * B.m 0 1 * x 1).re) : Good x B hB := by
  let b := B.m 0 1
  let t := conj (x 0) * x 1
  let k := if b = 0 then conj t else b
  let u := Complex.exp ((k.arg : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := by simp [u]
  have hpolar : (‖k‖ : ℂ) * u = k := Complex.norm_mul_exp_arg_mul_I k
  have huu : u * conj u = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  let v : Qubit → ℂ := ![1,u]
  have hv (i : Qubit) : ‖v i‖ = 1 := by fin_cases i <;> simp [v,hu]
  let U := basisUnitary v hv
  apply (good_rephase v hv x B hB).mp
  apply good_gauge
  · change 0 ≤ (B.M.conj U.val).mat 0 1
    rw [entry_rephase]
    change 0 ≤ 1 * b * conj u
    rw [one_mul]
    by_cases hb : b = 0
    · simp [hb]
    · have he : (‖b‖ : ℂ) * u = b := by simpa [k,hb] using hpolar
      rw [← he, mul_assoc, huu, mul_one]
      exact_mod_cast norm_nonneg b
  · change 0 ≤ (conj (1 * x 0) * (u * x 1)).re
    rw [one_mul, show conj (x 0) * (u * x 1) = u*t by dsimp [t]; ring]
    by_cases hb : b = 0
    · have he : (‖t‖ : ℂ) * u = conj t := by simpa [k,hb,Complex.norm_conj] using hpolar
      have e : (‖t‖ : ℂ) = u*t := by
        have ee := congrArg conj he
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj] at ee
        calc
          _ = u * ((‖t‖ : ℂ) * conj u) := by rw [mul_left_comm, huu, mul_one]
          _ = u*t := by rw [ee]
      rw [← e, Complex.ofReal_re]
      exact norm_nonneg _
    · have he : (‖b‖ : ℂ) * u = b := by simpa [k,hb] using hpolar
      change 0 ≤ (conj (x 0) * b * x 1).re at hx
      rw [show conj (x 0) * b * x 1 = b*t by dsimp [t]; ring, ← he, mul_assoc] at hx
      apply nonneg_of_mul_nonneg_right (a := ‖b‖) _ (norm_pos_iff.mpr hb)
      simpa [Complex.mul_re] using hx

/-- Diagonal phases fixing the first basis vector and rotating the second by angle `a`. -/
def phaseFactors (a : ℝ) : Qubit → ℂ := ![1, Complex.exp (a * Complex.I)]

/-- Each diagonal phase factor has unit norm. -/
theorem phaseFactors_norm (a : ℝ) (i : Qubit) : ‖phaseFactors a i‖ = 1 := by
  fin_cases i <;> simp [phaseFactors]

/-- Reference in the diagonal-unitary gauge with nonnegative upper off-diagonal entry. -/
def realGauge (B : QubitState) : QubitState :=
  let a := (B.m 0 1).arg
  rephaseState (basisUnitary (phaseFactors a) (phaseFactors_norm a)) B

theorem realGauge_pos (B : QubitState) (hB : B.m.PosDef) : (realGauge B).m.PosDef :=
  rephase_posDef _ B hB

theorem realGauge_entry (B : QubitState) : (realGauge B).m 0 1 = (‖B.m 0 1‖ : ℂ) := by
  let b := B.m 0 1
  let u := Complex.exp ((b.arg : ℂ)*Complex.I)
  change (B.M.conj _).mat 0 1 = _
  rw [entry_rephase]
  change 1*b*conj u = (‖b‖ : ℂ)
  have hu : u*conj u = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, u]
  have hb : (‖b‖ : ℂ)*u = b := Complex.norm_mul_exp_arg_mul_I b
  rw [one_mul, ← hb, mul_assoc, hu, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, show ‖u‖ = 1 by simp [u], mul_one]

/-- Passing to the real gauge preserves the modulus of each square-root entry. -/
theorem norm_sqrt_realGauge_entry (B : QubitState) (i j : Qubit) :
    ‖(realGauge B).M.sqrt.mat i j‖ = ‖B.M.sqrt.mat i j‖ := by
  let v := phaseFactors (B.m 0 1).arg
  let hv := phaseFactors_norm (B.m 0 1).arg
  let U := basisUnitary v hv
  change ‖(B.M.conj U.val).sqrt.mat i j‖ = _
  rw [HermitianMat.sqrt, HermitianMat.cfc_conj_unitary, entry_rephase]
  simp only [norm_mul, Complex.norm_conj, v, phaseFactors_norm, one_mul, mul_one]
  rfl

/-- At phase cosine zero the slack uses only diagonal entries and is invariant under
passing to the real nonnegative gauge. -/
theorem latitudeSlack_realGauge_zero (B : QubitState) (p : ℝ) : latitudeSlack (realGauge B) p 0 = latitudeSlack B p 0 := by
  let v := phaseFactors (B.m 0 1).arg
  let hv := phaseFactors_norm (B.m 0 1).arg
  let U := basisUnitary v hv
  have hw : weight (realGauge B) = weight B := weight_rephase v hv B
  have hr : recoveryAt (realGauge B) p = (recoveryAt B p).conj U.val := by
    unfold recoveryAt
    rw [hw]
    exact sandwich_rephase v hv B _
  have hk : (realGauge B).M.log = B.M.log.conj U.val :=
    HermitianMat.cfc_conj_unitary B.M Real.log U
  have diag (T : QubitObservable) (i : Qubit) : (T.conj U.val).mat i i = T.mat i i := by
    rw [entry_rephase, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    simp
  simp only [latitudeSlack, hr, hk, hw, quadratic, mul_zero, zero_mul, add_zero, diag]

/-- Standard chart representative with first amplitude real and nonnegative. -/
def azimuthKet (p θ : ℝ) (hp : p ∈ Set.Icc 0 1) : Ket Qubit where
  vec := ![(Real.sqrt p : ℂ), (Real.sqrt (1-p) : ℂ)*Complex.exp (θ * Complex.I)]
  normalized' := by simp [Fin.sum_univ_two, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]

private theorem azimuth_phase (p θ : ℝ) (hp : p ∈ Set.Icc 0 1) :
    HasPhase (azimuthKet p θ hp) (Real.cos θ) := by
  simp [HasPhase, azimuthKet, Ket.coe_fun_eq, Complex.mul_re, mul_assoc, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The original complex reference shifts the physical azimuth by the argument of B₀₁. -/
theorem good_azimuthKet_iff (B : QubitState) (hB : B.m.PosDef) (p θ : ℝ) (hp : p ∈ Set.Icc 0 1) :
    Good (azimuthKet p θ hp) B hB ↔ 0 ≤ latitudeSlack (realGauge B) p (Real.cos (θ+(B.m 0 1).arg)) := by
  let a := (B.m 0 1).arg
  have h := good_rephase (phaseFactors a) (phaseFactors_norm a) (azimuthKet p θ hp) B hB
  have he : rephaseKet (phaseFactors a) (phaseFactors_norm a) (azimuthKet p θ hp) =
      azimuthKet p (θ+a) hp := by
    apply Ket.ext
    intro i
    fin_cases i <;> simp [rephaseKet, azimuthKet, phaseFactors, Ket.coe_fun_eq, add_mul, Complex.exp_add]
    ring
  rw [he] at h
  have hg : 0 ≤ (realGauge B).m 0 1 := by rw [realGauge_entry]; exact_mod_cast norm_nonneg _
  apply h.symm.trans
  change Good (azimuthKet p (θ+a) hp) (realGauge B) (realGauge_pos B hB) ↔ 0 ≤ latitudeSlack (realGauge B) p (Real.cos (θ+a))
  simpa [azimuthKet, Ket.coe_fun_eq, Real.sq_sqrt hp.1] using
    good_iff_latitudeSlack (azimuthKet p (θ+a) hp) (realGauge B) (realGauge_pos B hB) hg _
      (azimuth_phase p (θ+a) hp)

end PetzPinching
