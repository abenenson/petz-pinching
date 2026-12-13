import PetzPinching.SharpResults

/-! # Ordinary Petz recovery after pinching a pure qubit

* Positive coupling: `sInf_couplingFractions_eq_limitFraction_of_pos` and
  `limitFraction_lt_goodFraction_of_coupling_pos`.
* A faithful sequence in the class: `familyParam_posDef`, `familyParam_coupling`,
  `tendsto_goodFraction_family`.
* Global minimum and non-attainment: `exists_min_limitFraction`,
  `sharpConstant_eq_iInf_limitFraction`, `exists_limitFraction_eq_sharpConstant`,
  `sharpConstant_lt_goodFraction_of_posDef`, `exists_tendsto_goodFraction_sharpConstant`.
* Zero coupling: `couplingFractions_zero` and `sInf_couplingFractions_zero`.
  The totalized formula at zero is a convention and has no area interpretation.
* Real nonnegative coherence: `zero_phase_log_margin` without ordering the diagonals.
* Ordered, positive real coherence: `antipodal_log_margin` and
  `limitSlack_neg_one_lt_latitudeSlack` on every interior latitude.
* Rational bounds on the minimum: `le_sharpConstant` and `sharpConstant_le_rational`.

Use `import PetzPinching.BlochBand` for the auxiliary spherical area, Bloch band
and Margenau–Hill results.
-/
