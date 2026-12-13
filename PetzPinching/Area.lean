import PetzPinching.Gauge
import PetzPinching.Boundary
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Good pure states on the Bloch sphere with its usual surface measure -/

noncomputable section
open scoped Matrix ComplexOrder Pointwise ENNReal
open ComplexConjugate MeasureTheory Set
namespace PetzPinching

abbrev BlochSpace := EuclideanSpace ℝ (Fin 3)

/-- The standard Bloch sphere, the unit sphere in Euclidean three-space. -/
abbrev BlochSphere := Metric.sphere (0 : BlochSpace) 1

private def northProb (n : BlochSphere) : ℝ := (1 + n.val 2) / 2

/-- Half the transverse Bloch coordinate, equal to the coherence conj(x₀)x₁. -/
def coherence (n : BlochSphere) : ℂ := ⟨n.val 0 / 2, n.val 1 / 2⟩

private theorem sphere_sq (n : BlochSphere) :
    n.val 0 ^ 2 + n.val 1 ^ 2 + n.val 2 ^ 2 = 1 := by
  have hn : ‖n.val‖ = 1 := by simp
  have e := EuclideanSpace.norm_sq_eq n.val
  rw [hn, one_pow] at e
  simpa [Fin.sum_univ_three, add_assoc] using e.symm

private theorem northProb_mem (n : BlochSphere) : northProb n ∈ Icc 0 1 := by
  unfold northProb
  constructor <;> nlinarith [sphere_sq n, sq_nonneg (n.val 0), sq_nonneg (n.val 1)]

private theorem coherence_sq (n : BlochSphere) :
    ‖coherence n‖ ^ 2 = northProb n * (1-northProb n) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change n.val 0/2 * (n.val 0/2) + n.val 1/2 * (n.val 1/2) = _
  unfold northProb
  nlinarith [sphere_sq n]

private def secondAmp (n : BlochSphere) : ℂ :=
  if northProb n = 0 then 1 else coherence n / (Real.sqrt (northProb n) : ℝ)

private theorem second_sq (n : BlochSphere) : ‖secondAmp n‖ ^ 2 = 1-northProb n := by
  by_cases h : northProb n = 0
  · simp [secondAmp, h]
  · rw [secondAmp, ite_eq_right h, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (northProb_mem n).1, coherence_sq]
    field_simp

/-- A normalized representative of a Bloch-sphere point, with an explicit south-pole chart. -/
def blochKet (n : BlochSphere) : Ket Qubit where
  vec := ![(Real.sqrt (northProb n) : ℂ), secondAmp n]
  normalized' := by
    simp [Fin.sum_univ_two, second_sq, Real.sq_sqrt (northProb_mem n).1]

theorem bloch_coherence (n : BlochSphere) :
    conj (blochKet n 0) * blochKet n 1 = coherence n := by
  change conj (Real.sqrt (northProb n) : ℂ) * secondAmp n = _
  rw [Complex.conj_ofReal]
  by_cases h : northProb n = 0
  · have e := coherence_sq n
    rw [h, zero_mul] at e
    have h0 : ‖coherence n‖ = 0 := by nlinarith [norm_nonneg (coherence n)]
    simp [h, norm_eq_zero.mp h0]
  · unfold secondAmp
    rw [ite_eq_right h]
    field_simp [show (Real.sqrt (northProb n) : ℂ) ≠ 0 by
      exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (northProb_mem n).1 (Ne.symm h))).ne']

/-- Pure states satisfying Bhattacharya's inequality as a subset of the standard Bloch sphere. -/
def goodRegion (B : QubitState) (hB : B.m.PosDef) : Set BlochSphere :=
  {n | Good (blochKet n) B hB}

private theorem first_weight (n : BlochSphere) : ‖blochKet n 0‖ ^ 2 = northProb n := by
  simp [blochKet, Ket.coe_fun_eq, Real.sq_sqrt (northProb_mem n).1]

private theorem bloch_weights (n : BlochSphere) :
    weight (MState.pure (blochKet n)) = probs (northProb n) := by
  rw [pure_probs, first_weight]

/-- The usual Bloch vector of a normalized ket, with transverse coordinate 2 conj(x₀)x₁. -/
def blochPoint (x : Ket Qubit) : BlochSphere := by
  let t := conj (x 0) * x 1
  let p := ‖x 0‖ ^ 2
  let v : BlochSpace := WithLp.toLp 2 ![2*t.re,2*t.im,2*p-1]
  refine ⟨v, ?_⟩
  have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    simpa only [Fin.sum_univ_two, Ket.coe_fun_eq] using x.normalized'
  have he : t.re^2+t.im^2 = p*(1-p) := by
    calc
      _ = ‖t‖^2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      _ = p*(1-p) := by
        rw [show ‖t‖ = ‖x 0‖*‖x 1‖ by simp [t], mul_pow]
        rw [show 1-p = ‖x 1‖^2 by dsimp [p]; linarith]
  rw [Metric.mem_sphere, dist_zero_right]
  have hnorm := EuclideanSpace.norm_sq_eq v
  change ‖v‖^2 = _ at hnorm
  simp [v, Fin.sum_univ_three] at hnorm
  nlinarith [norm_nonneg v]

theorem blochPoint_blochKet (n : BlochSphere) : blochPoint (blochKet n) = n := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [blochPoint, bloch_coherence, first_weight, coherence, northProb] <;> ring

theorem pure_blochKet_blochPoint (x : Ket Qubit) :
    MState.pure (blochKet (blochPoint x)) = MState.pure x := by
  let n := blochPoint x
  have hp : northProb n = ‖x 0‖^2 := by simp [n, northProb, blochPoint]
  have hc : coherence n = conj (x 0)*x 1 := by
    apply Complex.ext <;> simp [n, coherence, blochPoint]
  have w := bloch_weights n
  rw [hp, ← pure_probs x] at w
  have diag (i : Qubit) : (MState.pure (blochKet n)).m i i = (MState.pure x).m i i := by
    have e := congrFun w i
    simp only [pure_weight] at e
    simp only [MState.pure_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, e]
  have off : (MState.pure (blochKet n)).m 1 0 = (MState.pure x).m 1 0 := by
    simpa only [MState.pure_apply, mul_comm] using (bloch_coherence n).trans hc
  apply MState.ext_m
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact ((MState.pure (blochKet n)).M.H.apply 0 1).symm.trans
      ((congrArg star off).trans ((MState.pure x).M.H.apply 0 1))
  · exact off
  · exact diag 1

/-- Membership of a physical ket in the measured set is independent of its global phase. -/
theorem blochPoint_mem_iff (x : Ket Qubit) (B : QubitState) (hB : B.m.PosDef) :
    blochPoint x ∈ goodRegion B hB ↔ Good x B hB := by
  change Good _ _ _ ↔ _
  unfold Good
  rw [pure_blochKet_blochPoint]

private def form (n : BlochSphere) (T : QubitObservable) : ℝ :=
  northProb n*(T.mat 0 0).re + (1-northProb n)*(T.mat 1 1).re + 2*(T.mat 0 1*coherence n).re

private theorem expect_form (n : BlochSphere) (T : QubitObservable) :
    expect (blochKet n) T = form n T := by
  let x := blochKet n
  have hw (i : Qubit) : (MState.pure x).m i i = (probs (northProb n) i : ℂ) := by
    rw [← bloch_weights, MState.pure_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, pure_weight]
  have hc := bloch_coherence n
  have e10 : (MState.pure x).m 1 0 = coherence n := by
    rw [MState.pure_apply, mul_comm]
    exact hc
  have e01 : (MState.pure x).m 0 1 = conj (coherence n) := by
    rw [← e10]
    exact ((MState.pure x).M.H.apply 0 1).symm
  rw [expect, HermitianMat.inner_eq_re_trace]
  change (((MState.pure x).m * T.mat).trace).re = _
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, hw, e01, e10,
    ← T.H.apply 1 0, Complex.star_def, form]
  simp [probs, Complex.mul_re]
  ring

private def overlap (B : QubitState) (n : BlochSphere) : ℝ :=
  form n (recoveryAt B (northProb n))

private def cost (B : QubitState) (n : BlochSphere) : ℝ :=
  ∑ i, (probs (northProb n) i * Real.log (probs (northProb n) i) -
    probs (northProb n) i * Real.log (weight B i))

private theorem cost_eq (B : QubitState) (hB : B.m.PosDef) (p : ℝ) (i : Qubit) :
    probs p i * Real.log (probs p i / weight B i) =
      probs p i * Real.log (probs p i) - probs p i * Real.log (weight B i) := by
  by_cases h : probs p i = 0
  · simp [h]
  · rw [Real.log_div h (weight_pos B hB i).ne', mul_sub]

private theorem slack_bloch (B : QubitState) (hB : B.m.PosDef) (n : BlochSphere) :
    slack (blochKet n) B hB = Real.log (overlap B n) - form n B.M.log - cost B n := by
  unfold slack overlap cost
  simp only [recoveryAt_eq, first_weight, expect_form, ratio, bloch_weights, cost_eq B hB]

private theorem north_cont : Continuous northProb := by unfold northProb; fun_prop
private theorem coherence_cont : Continuous coherence := by
  unfold coherence
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem probs_cont (i : Qubit) : Continuous (fun n ↦ probs (northProb n) i) := by
  fin_cases i
  · exact north_cont
  · exact continuous_const.sub north_cont

private theorem form_cont (T : BlochSphere → QubitObservable)
    (hT : ∀ i j, Continuous (fun n ↦ (T n).mat i j)) : Continuous (fun n ↦ form n (T n)) := by
  unfold form
  have hp := north_cont
  have hc := coherence_cont
  fun_prop

private theorem overlap_cont (B : QubitState) : Continuous (overlap B) := by
  apply form_cont
  intro i j
  simp only [recoveryAt, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num only [ite_true, Fin.zero_eq_one_iff, Fin.isValue, one_ne_zero, zero_ne_one, ite_false]
  have hp := probs_cont
  fun_prop

private theorem cost_cont (B : QubitState) : Continuous (cost B) := by
  unfold cost
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_mul_log.comp (probs_cont i)).sub ((probs_cont i).mul continuous_const)

/-- The physical good set is measurable for the usual surface measure. -/
theorem goodRegion_measurable (B : QubitState) (hB : B.m.PosDef) :
    MeasurableSet (goodRegion B hB) := by
  have e : goodRegion B hB = {n | 0 ≤ Real.log (overlap B n) - form n B.M.log - cost B n} := by
    ext n
    exact (good_iff_slack _ _ _).trans (by rw [slack_bloch]; rfl)
  rw [e]
  exact measurableSet_le measurable_const
    (((Real.measurable_log.comp (overlap_cont B).measurable).sub
      (form_cont (fun _ ↦ B.M.log) (fun _ _ ↦ continuous_const)).measurable).sub
      (cost_cont B).measurable)

private def favorable (B : QubitState) : Set BlochSphere :=
  {n | 0 ≤ (B.m 0 1 * coherence n).re}

private theorem favorable_good (B : QubitState) (hB : B.m.PosDef) :
    favorable B ⊆ goodRegion B hB := by
  intro n hn
  apply good_hemisphere
  change 0 ≤ (B.m 0 1 * coherence n).re at hn
  rwa [mul_comm (conj (blochKet n 0)), mul_assoc, bloch_coherence]

def anti (n : BlochSphere) : BlochSphere :=
  ⟨-n.val, by simp⟩

private theorem anti_continuous : Continuous anti := by
  exact Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

private theorem anti_invol (n : BlochSphere) : anti (anti n) = n :=
  Subtype.ext (neg_neg _)

private theorem area_anti {s : Set BlochSphere} (hs : MeasurableSet s) :
    (volume : Measure BlochSpace).toSphere (anti ⁻¹' s) = volume.toSphere s := by
  rw [Measure.toSphere_apply' _ (anti_continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let rad := Ioo (0 : ℝ) 1
  have eqn : rad • ((↑) '' (anti ⁻¹' s) : Set BlochSpace) =
      -(rad • ((↑) '' s) : Set BlochSpace) := by
    ext y
    constructor
    · rintro ⟨r,hr,_,⟨n,hn,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨anti n,hn,rfl⟩,smul_neg _ _⟩
    · intro h
      change -y ∈ rad • ((↑) '' s : Set BlochSpace) at h
      obtain ⟨r,hr,_,⟨n,hn,rfl⟩,hry⟩ := h
      refine ⟨r,hr,_,⟨anti n,?_,rfl⟩,?_⟩
      · simpa only [mem_preimage,anti_invol] using hn
      · change r • -n.val = y
        change r • n.val = -y at hry
        rw [smul_neg,hry,neg_neg]
  rw [eqn, Measure.measure_neg]

private theorem coherence_anti (n : BlochSphere) : coherence (anti n) = -coherence n := by
  apply Complex.ext <;> simp [coherence, anti, neg_div]

private theorem favorable_measurable (B : QubitState) : MeasurableSet (favorable B) := by
  apply measurableSet_le measurable_const
  unfold coherence
  fun_prop

/-- The good region has at least one half of the usual surface area of the Bloch sphere. -/
theorem area_half_le (B : QubitState) (hB : B.m.PosDef) :
    (volume : Measure BlochSpace).toSphere univ / 2 ≤
      (volume : Measure BlochSpace).toSphere (goodRegion B hB) := by
  let μ := (volume : Measure BlochSpace).toSphere
  have hall : favorable B ∪ anti ⁻¹' favorable B = univ := by
    apply eq_univ_of_forall
    intro n
    rcases le_total 0 (B.m 0 1 * coherence n).re with h | h
    · exact Or.inl h
    · right
      change 0 ≤ (B.m 0 1 * coherence (anti n)).re
      rw [coherence_anti, mul_neg, Complex.neg_re]
      exact neg_nonneg.mpr h
  have e := measure_union_le (μ := μ) (favorable B) (anti ⁻¹' favorable B)
  rw [hall, show μ (anti ⁻¹' favorable B) = μ (favorable B) from
    area_anti (favorable_measurable B), ← two_mul] at e
  apply le_trans _ (measure_mono (favorable_good B hB))
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr (by simpa only [mul_comm] using e)

private def strictRegion (B : QubitState) : Set BlochSphere :=
  {n | Real.exp (form n B.M.log + cost B n) < overlap B n}

private theorem strictRegion_open (B : QubitState) : IsOpen (strictRegion B) :=
  isOpen_lt ((form_cont (fun _ ↦ B.M.log) (fun _ _ ↦ continuous_const)).add (cost_cont B)).rexp
    (overlap_cont B)

private theorem strictRegion_good (B : QubitState) (hB : B.m.PosDef) :
    strictRegion B ⊆ goodRegion B hB := by
  intro n h
  change Real.exp _ < _ at h
  have ho := (Real.exp_pos _).trans h
  have e := (Real.lt_log_iff_exp_lt ho).mpr h
  apply (good_iff_slack _ _ _).mpr
  rw [slack_bloch]
  linarith

private theorem polar_strict (B : QubitState) (hB : B.m.PosDef) (hne : B.m 0 1 ≠ 0)
    (n : BlochSphere) (i : Qubit) (hp : northProb n = if i = 0 then 1 else 0)
    (hc : coherence n = 0) : n ∈ strictRegion B := by
  have ho : overlap B n = (B.M.sqrt.mat i i).re^2 / weight B i := by
    unfold overlap form
    rw [hp, hc]
    have e := overlap_pole B hB i
    fin_cases i <;> simpa using e
  have hK : form n B.M.log = (B.M.log.mat i i).re := by
    unfold form
    rw [hp, hc]
    fin_cases i <;> simp
  have hcost : cost B n = -Real.log (weight B i) := by
    unfold cost
    rw [hp]
    fin_cases i <;> simp [Fin.sum_univ_two, probs]
  have hr := (Complex.pos_iff.mp ((HermitianMat.sqrt_posDef hB).diag_pos (i := i))).1
  have hb := weight_pos B hB i
  change Real.exp (form n B.M.log + cost B n) < overlap B n
  rw [ho, hK, hcost, ← Real.lt_log_iff_exp_lt (div_pos (sq_pos_of_pos hr) hb),
    Real.log_div (pow_ne_zero _ hr.ne') hb.ne', Real.log_pow]
  simpa only [Nat.cast_ofNat, sub_eq_add_neg, add_lt_add_iff_right] using
    (log_ref_diagonal_lt B hB hne i)

private def northPole : BlochSphere :=
  ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩

private theorem north_good_pair (B : QubitState) (hB : B.m.PosDef) (hne : B.m 0 1 ≠ 0) :
    northPole ∈ strictRegion B ∩ anti ⁻¹' strictRegion B := by
  constructor
  · apply polar_strict B hB hne _ 0
    · norm_num [northProb, northPole, PiLp.single_apply]
    · apply Complex.ext <;> norm_num [coherence, northPole, PiLp.single_apply]
  · apply polar_strict B hB hne (anti northPole) 1
    · norm_num [northProb, northPole, anti, PiLp.single_apply]
    · apply Complex.ext <;> norm_num [coherence, northPole, anti, PiLp.single_apply]

/-- The normalized surface area of Bhattacharya's measurable good set on the usual Bloch sphere. -/
def goodFraction (B : QubitState) (hB : B.m.PosDef) : ℝ :=
  let μ := (volume : Measure BlochSpace).toSphere
  μ.real (goodRegion B hB) / μ.real univ

/-- Every antipodal pair has a good member. Inclusion–exclusion counts those
pairs for which both members are good. -/
theorem area_good_antipodal (B : QubitState) (hB : B.m.PosDef) :
    let μ := (volume : Measure BlochSpace).toSphere
    let g := goodRegion B hB
    μ.real univ + μ.real (g ∩ anti ⁻¹' g) = 2 * μ.real g := by
  let μ := (volume : Measure BlochSpace).toSphere
  let g := goodRegion B hB
  have hg := goodRegion_measurable B hB
  have hall : g ∪ anti ⁻¹' g = univ := by
    apply eq_univ_of_forall
    intro n
    rcases le_total 0 (B.m 0 1 * coherence n).re with h | h
    · exact Or.inl (favorable_good B hB h)
    · apply Or.inr
      apply favorable_good B hB
      change 0 ≤ (B.m 0 1 * coherence (anti n)).re
      rw [coherence_anti, mul_neg, Complex.neg_re]
      exact neg_nonneg.mpr h
  have he := measureReal_union_add_inter (μ := μ) (s := g) (anti_continuous.measurable hg)
  have hanti : μ.real (anti ⁻¹' g) = μ.real g := congrArg ENNReal.toReal (area_anti hg)
  rw [hall,hanti] at he
  simpa only [two_mul] using he

/-- For every nondiagonal faithful qubit, the good area is strictly larger than one half. -/
theorem goodFraction_gt_half (B : QubitState) (hB : B.m.PosDef) (hne : B.m 0 1 ≠ 0) :
    1/2 < goodFraction B hB := by
  let μ := (volume : Measure BlochSpace).toSphere
  let g := goodRegion B hB
  have hopen : IsOpen (strictRegion B ∩ anti ⁻¹' strictRegion B) :=
    (strictRegion_open B).inter ((strictRegion_open B).preimage anti_continuous)
  have hpos : 0 < μ (g ∩ anti ⁻¹' g) := by
    apply (hopen.measure_pos μ ⟨northPole,north_good_pair B hB hne⟩).trans_le
    exact measure_mono (inter_subset_inter (strictRegion_good B hB)
      (preimage_mono (strictRegion_good B hB)))
  have hpos' : 0 < μ.real (g ∩ anti ⁻¹' g) :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hu : 0 < μ.real univ := hpos'.trans_le (measureReal_mono (subset_univ _))
  have he : μ.real univ + μ.real (g ∩ anti ⁻¹' g) = 2 * μ.real g := area_good_antipodal B hB
  change 1/2 < μ.real g / μ.real univ
  rw [lt_div_iff₀ hu]
  linarith

/-- Diagonal references have good fraction one. -/
theorem goodFraction_diagonal (B : QubitState) (hB : B.m.PosDef) (hd : B.m 0 1 = 0) :
    goodFraction B hB = 1 := by
  have hg : goodRegion B hB = univ := by
    apply eq_univ_of_forall
    intro n
    exact good_hemisphere _ B hB (by simp [hd])
  let μ := (volume : Measure BlochSpace).toSphere
  have hn : 0 < μ univ := isOpen_univ.measure_pos μ ⟨northPole, trivial⟩
  have hr : 0 < μ.real univ := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  unfold goodFraction
  rw [hg, div_self hr.ne']

/-- For each faithful reference the good region occupies strictly more than half the sphere. -/
theorem goodFraction_gt_half_of_posDef (B : QubitState) (hB : B.m.PosDef) :
    1 / 2 < goodFraction B hB := by
  by_cases hd : B.m 0 1 = 0
  · rw [goodFraction_diagonal B hB hd]
    norm_num
  · exact goodFraction_gt_half B hB hd

end PetzPinching
