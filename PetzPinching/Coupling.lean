import PetzPinching.NonAttainment

/-! # Matched coupling independent of the phase and the ordering of the basis -/

noncomputable section
open Set Filter
open scoped ComplexOrder Topology
namespace PetzPinching

/-- Magnitude of the off-diagonal of the square root divided by its smaller diagonal. -/
def coupling (B : QubitState) : ℝ :=
  ‖B.M.sqrt.mat 0 1‖ / min ‖B.M.sqrt.mat 0 0‖ ‖B.M.sqrt.mat 1 1‖

private theorem coupling_realGauge (B : QubitState) : coupling (realGauge B) = coupling B := by
  simp only [coupling, norm_sqrt_realGauge_entry]

private theorem coupling_swap (B : QubitState) : coupling (swapState B) = coupling B := by
  obtain ⟨h0,h01,_,h1⟩ := swap_entries B.M.sqrt
  rw [coupling,coupling,swapState_sqrt,h0,h01,h1,min_comm,← B.M.sqrt.H.apply 1 0]
  exact congrArg (· / min ‖B.M.sqrt.mat 0 0‖ ‖B.M.sqrt.mat 1 1‖) (norm_star _)

/-- In the ordered real gauge, the intrinsic coupling equals the matched ratio. -/
theorem coupling_eq_matchedSigma (B : QubitState) (hB : B.m.PosDef) (hg : 0 ≤ B.m 0 1)
    (hd : weight B 1 ≤ weight B 0) : coupling B = matchedSigma B := by
  obtain ⟨a,b,c,hs,ha,hb,hc,_,h0,h1,hm⟩ := sqrt_data B hB hg
  have hab : b ≤ a := by nlinarith
  rw [coupling,hs,hm]
  simp [sym,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_pos ha,abs_of_pos hb,
    min_eq_right hab]

/-- Reduction to ordered coordinates preserves the coupling as well as the area. -/
theorem exists_ordered_reference (B : QubitState) (hB : B.m.PosDef) :
    ∃ C : QubitState, ∃ hC : C.m.PosDef, 0 ≤ C.m 0 1 ∧ weight C 1 ≤ weight C 0 ∧
      matchedSigma C = coupling B ∧ goodFraction C hC = goodFraction B hB := by
  let R := realGauge B
  have hr := realGauge_pos B hB
  have hg : 0 ≤ R.m 0 1 := by simp [R,realGauge_entry]
  by_cases hd : weight R 1 ≤ weight R 0
  · exact ⟨R,hr,hg,hd,(coupling_eq_matchedSigma R hr hg hd).symm.trans (coupling_realGauge B),
      goodFraction_realGauge B hB⟩
  · have hs := swapState_posDef R hr
    have hsg := swapState_gauge R hg
    have hsd : weight (swapState R) 1 ≤ weight (swapState R) 0 := by
      rw [(weight_swapState R).1,(weight_swapState R).2]; exact le_of_not_ge hd
    exact ⟨_,hs,hsg,hsd,(coupling_eq_matchedSigma _ hs hsg hsd).symm.trans
      ((coupling_swap R).trans (coupling_realGauge B)),
      (goodFraction_swapState R hr hg).trans (goodFraction_realGauge B hB)⟩

/-- The good fractions at exactly one coupling, over all faithful qubit references. -/
def couplingFractions (σ : ℝ) : Set ℝ :=
  {v | ∃ B : QubitState, ∃ hB : B.m.PosDef, coupling B = σ ∧ goodFraction B hB = v}

/-- The explicit limiting family lies in the specified coupling class at every step. -/
theorem familyParam_coupling {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    coupling (familyState σ (familyParam σ n)) = σ := by
  obtain ⟨hd,hm⟩ := familyParam_ordered_matched hσ.le n
  have he : 0 < familyParam σ n := by unfold familyParam; positivity
  exact (coupling_eq_matchedSigma _ (familyParam_posDef ..) (familyState_gauge hσ.le he) hd).trans hm

/-- At each positive intrinsic coupling, the limiting family approaches the class from within. -/
theorem sInf_couplingFractions_le_limitFraction {σ : ℝ} (hσ : 0 < σ) :
    sInf (couplingFractions σ) ≤ limitFraction (σ ^ 2) := by
  have bounded : BddBelow (couplingFractions σ) := by
    refine ⟨31 / 50, ?_⟩
    rintro v ⟨B, hB, _, rfl⟩
    exact goodFraction_ge B hB
  apply ge_of_tendsto (tendsto_goodFraction_family hσ)
  exact Eventually.of_forall fun n ↦ csInf_le bounded
    ⟨_, familyParam_posDef σ n, familyParam_coupling hσ n, rfl⟩

/-- The fixed-coupling infimum at coupling at least four lies between three quarters and
the limiting fraction. The upper comparison is superseded by the exact positive coupling law
`sInf_couplingFractions_eq_limitFraction_of_pos`. The lower bound still controls the large tail. -/
theorem sInf_couplingFractions_mem_Icc_of_four_le {σ : ℝ} (hσ : 4 ≤ σ) :
    sInf (couplingFractions σ) ∈ Icc (3 / 4 : ℝ) (limitFraction (σ ^ 2)) := by
  have hpos : 0 < σ := by linarith
  refine ⟨le_csInf ⟨_, _, familyParam_posDef σ 0, familyParam_coupling hpos 0, rfl⟩ ?_,
    sInf_couplingFractions_le_limitFraction hpos⟩
  rintro v ⟨B, hB, he, rfl⟩
  obtain ⟨C, hC, hg, hd, hm, hf⟩ := exists_ordered_reference B hB
  rw [← hf]
  exact goodFraction_ge_three_quarters_of_large_coupling C hC hg hd ((hm.trans he).symm ▸ hσ)

end PetzPinching
