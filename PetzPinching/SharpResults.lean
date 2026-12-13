import PetzPinching.CouplingLaw
import PetzPinching.LimitMinimum

/-!
# The sharp constant and strict non-attainment

The positive coupling law and the family limit give `sharpConstant_eq_iInf_limitFraction`
and `sharpConstant_lt_goodFraction_of_posDef`. The minimum is attained on the limiting
curve by `exists_limitFraction_eq_sharpConstant`.
-/

open Set Filter
open scoped ComplexOrder Topology

namespace PetzPinching

private theorem iInf_limitFraction_lt_goodFraction (B : QubitState) (hB : B.m.PosDef) :
    (⨅ ρ : Ioi (0 : ℝ), limitFraction ρ) < goodFraction B hB := by
  have hpos (C : QubitState) (hC : C.m.PosDef) (hs : 0 < coupling C) :
      (⨅ ρ : Ioi (0 : ℝ), limitFraction ρ) < goodFraction C hC :=
    (ciInf_le bddBelow_limitFraction ⟨_, pow_pos hs 2⟩).trans_lt
      (limitFraction_lt_goodFraction_of_coupling_pos C hC hs)
  have hσ : 0 ≤ coupling B :=
    div_nonneg (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))
  rcases hσ.lt_or_eq with hs | hs
  · exact hpos B hB hs
  -- The zero class has full area. Compare it with a faithful member at coupling one.
  have hmem : goodFraction B hB ∈ couplingFractions 0 := ⟨B, hB, hs.symm, rfl⟩
  rw [couplingFractions_zero, mem_singleton_iff] at hmem
  rw [hmem]
  have hw : 0 < coupling (familyState 1 (familyParam 1 0)) := by
    rw [familyParam_coupling one_pos 0]
    exact one_pos
  apply (hpos _ (familyParam_posDef 1 0) hw).trans_le
  unfold goodFraction
  exact div_le_one_of_le₀ (MeasureTheory.measureReal_mono (subset_univ _))
    MeasureTheory.measureReal_nonneg

/-- The sharp constant is the infimum of the limiting fractions. -/
theorem sharpConstant_eq_iInf_limitFraction :
    sharpConstant = ⨅ ρ : Set.Ioi (0 : ℝ), limitFraction ρ := by
  apply le_antisymm
  · have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr one_pos⟩⟩
    exact le_ciInf fun ρ ↦ sharpConstant_le_limitFraction ρ.2
  · have : Nonempty {B : QubitState // B.m.PosDef} := ⟨⟨_, familyParam_posDef 0 0⟩⟩
    exact le_ciInf fun B ↦ (iInf_limitFraction_lt_goodFraction B.1 B.2).le

/-- Every faithful reference has good fraction strictly above the sharp constant. -/
theorem sharpConstant_lt_goodFraction_of_posDef (B : QubitState) (hB : B.m.PosDef) :
    sharpConstant < goodFraction B hB := by
  rw [sharpConstant_eq_iInf_limitFraction]
  exact iInf_limitFraction_lt_goodFraction B hB

/-- The sharp constant is the limiting area at a positive minimizing parameter. -/
theorem exists_limitFraction_eq_sharpConstant :
    ∃ ρ : ℝ, 0 < ρ ∧ sharpConstant = limitFraction ρ := by
  obtain ⟨ρ,hρ,hm⟩ := exists_min_limitFraction
  refine ⟨ρ,hρ,le_antisymm (sharpConstant_le_limitFraction hρ) ?_⟩
  rw [sharpConstant_eq_iInf_limitFraction]
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨ρ,hρ⟩⟩
  exact le_ciInf fun r ↦ hm r.2

/-- A single positive coupling gives a faithful sequence approaching the global sharp constant. -/
theorem exists_tendsto_goodFraction_sharpConstant :
    ∃ σ : ℝ, 0 < σ ∧ Tendsto (fun n ↦ goodFraction (familyState σ (familyParam σ n))
      (familyParam_posDef σ n)) atTop (𝓝 sharpConstant) := by
  obtain ⟨r,hr,he⟩ := exists_limitFraction_eq_sharpConstant
  exact ⟨Real.sqrt r,Real.sqrt_pos.mpr hr,by
    simpa only [Real.sq_sqrt hr.le,← he] using tendsto_goodFraction_family (Real.sqrt_pos.mpr hr)⟩

end PetzPinching
