import PetzPinching
import QuantumInfo.States.Pure.Qubit

open PetzPinching

example : Qubit = Fin 2 := rfl

#print axioms sInf_couplingFractions_eq_limitFraction_of_pos
#print axioms limitFraction_lt_goodFraction_of_coupling_pos
#print axioms familyParam_posDef
#print axioms familyParam_coupling
#print axioms tendsto_goodFraction_family
#print axioms exists_min_limitFraction
#print axioms sharpConstant_eq_iInf_limitFraction
#print axioms exists_limitFraction_eq_sharpConstant
#print axioms sharpConstant_lt_goodFraction_of_posDef
#print axioms exists_tendsto_goodFraction_sharpConstant
#print axioms couplingFractions_zero
#print axioms sInf_couplingFractions_zero
#print axioms antipodal_log_margin
#print axioms limitSlack_neg_one_lt_latitudeSlack
#print axioms le_sharpConstant
#print axioms sharpConstant_le_rational
#print axioms zero_phase_log_margin
