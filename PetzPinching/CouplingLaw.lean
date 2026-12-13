import PetzPinching.Coupling
import PetzPinching.PairedEndpoint

/-!
# Good fractions at fixed intrinsic coupling

At every positive coupling,
`sInf_couplingFractions_eq_limitFraction_of_pos` gives the exact infimum and
`limitFraction_lt_goodFraction_of_coupling_pos` shows that no faithful reference attains it.
At zero, `couplingFractions_zero` gives the singleton `{1}`, while `limitFraction_zero`
evaluates the totalized formula to `1 / 2`.
-/

open scoped ComplexOrder
namespace PetzPinching

/-- Every faithful reference of positive intrinsic coupling lies strictly above the
limiting fraction at its own coupling. -/
theorem limitFraction_lt_goodFraction_of_coupling_pos (B : QubitState) (hB : B.m.PosDef)
    (hσ : 0 < coupling B) : limitFraction (coupling B ^ 2) < goodFraction B hB := by
  obtain ⟨C, hC, hg, hd, hm, hf⟩ := exists_ordered_reference B hB
  rw [← hm] at hσ ⊢
  rw [← hf]
  have hn : C.m 0 1 ≠ 0 := by
    intro he
    rw [matchedSigma, sqrt_mat_eq C hC hg, he] at hσ
    simp [sym] at hσ
  exact limitFraction_lt_goodFraction C hC hg hn
    (antipodalComparison_of_ordered C hC (lt_of_le_of_ne hg hn.symm) hd)

/-- At any positive intrinsic coupling, the limiting fraction is the exact infimum of
the good fractions over faithful references with that coupling. -/
theorem sInf_couplingFractions_eq_limitFraction_of_pos {σ : ℝ} (hσ : 0 < σ) :
    sInf (couplingFractions σ) = limitFraction (σ ^ 2) := by
  refine le_antisymm (sInf_couplingFractions_le_limitFraction hσ) (le_csInf ?_ ?_)
  · exact ⟨_, _, familyParam_posDef σ 0, familyParam_coupling hσ 0, rfl⟩
  rintro _ ⟨B, hB, rfl, rfl⟩
  exact (limitFraction_lt_goodFraction_of_coupling_pos B hB hσ).le

/-- At zero intrinsic coupling every faithful reference has good fraction one. -/
theorem couplingFractions_zero : couplingFractions 0 = {1} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨?_, ?_⟩
  · obtain ⟨hd, hm⟩ := familyParam_ordered_matched (σ := 0) le_rfl 0
    have hB := familyParam_posDef 0 0
    have he : 0 < familyParam 0 0 := by norm_num [familyParam]
    have hg := familyState_gauge (σ := 0) le_rfl he
    exact ⟨_, _, hB, (coupling_eq_matchedSigma _ hB hg hd).trans hm, rfl⟩
  rintro _ ⟨B, hB, hσ, rfl⟩
  obtain ⟨C, hC, hg, _, hm, hf⟩ := exists_ordered_reference B hB
  rw [← hf]
  apply goodFraction_diagonal
  by_contra hn
  exact (matchedSigma_pos C hC hg hn).ne' (hm.trans hσ)

/-- The physical infimum at zero coupling is one. -/
theorem sInf_couplingFractions_zero : sInf (couplingFractions 0) = 1 := by
  rw [couplingFractions_zero, csInf_singleton]

/-- Totalized division gives the literal formula a different value at zero. -/
theorem limitFraction_zero : limitFraction 0 = 1 / 2 := by
  simp [limitFraction, limitRatio]

end PetzPinching
