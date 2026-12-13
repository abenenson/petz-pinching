import Mathlib.Analysis.MeanInequalities

/-!
# Pairing spectral and diagonal weights

The upper spectral weight and the first diagonal weight can occur in either order.
`paired_amgm_le` uses the common part and the two remaining weights in weighted AM–GM.
-/

open Real Set
namespace PetzPinching

private theorem exp_log_mean_le {x y z i j k : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hs : i + j + k = 1) :
    exp (log x * i + log y * j + log z * k) ≤ i * x + j * y + k * z := by
  simpa only [rpow_def_of_pos hx, rpow_def_of_pos hy, rpow_def_of_pos hz, exp_add] using
    geom_mean_le_arith_mean3_weighted hi hj hk hx.le hy.le hz.le hs

/-- Pair the spectral weights with the ordered diagonal entries. The same upper weight
`δ` occurs in the arithmetic and geometric means, including at the ends of the interval. -/
theorem paired_amgm_le {p q r u v c L l δ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hv : 0 < v) (hvu : v ≤ u)
    (hl : 0 < l) (huL : u ≤ L) (hdet : L * l = u * v - c ^ 2) (hδ : δ ∈ Icc 0 1)
    (hN : δ * L + (1 - δ) * l = p * u + q * v - 2 * r * c) :
    exp (δ * log L + (1 - δ) * log l - p * log u - q * log v) ≤
      max (1 - 2 * (c / u * r) - q * (c / u) * (c / v - c / u)) (1 - 2 * r * (c / v)) := by
  have hu := hv.trans_le hvu
  have hL := hu.trans_le huL
  have hp' : p = 1 - q := by linarith only [hpq]
  have huv := sub_nonneg.mpr hvu
  rcases le_total δ p with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have ham := exp_log_mean_le (div_pos hL hu) (div_pos hl hu) (div_pos hl hv)
      hδ.1 (sub_nonneg.mpr h) hq (by linarith only [hpq])
    rw [log_div hL.ne' hu.ne', log_div hl.ne' hu.ne', log_div hl.ne' hv.ne'] at ham
    have hsmall : l / v ≤ 1 - c / u * (c / v) := by
      have he := (mul_le_mul_of_nonneg_right huL hl.le).trans_eq hdet
      field_simp
      linarith only [he]
    calc
      _ = exp ((log L - log u) * δ + (log l - log u) * (p - δ) + (log l - log v) * q) := by
        rw [hp']
        ring_nf
      _ ≤ _ := ham
      _ = (δ * L + (1 - δ) * l) / u + q * ((u - v) / u) * (l / v) := by
        rw [hp']
        field_simp
        ring
      _ ≤ (δ * L + (1 - δ) * l) / u + q * ((u - v) / u) * (1 - c / u * (c / v)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (by positivity))
      _ = _ := by
        rw [hN, hp']
        field_simp
        ring
  · refine le_trans ?_ (le_max_right _ _)
    have ham := exp_log_mean_le (div_pos hL hu) (div_pos hL hv) (div_pos hl hv)
      hp (sub_nonneg.mpr h) (sub_nonneg.mpr hδ.2) (by ring)
    rw [log_div hL.ne' hu.ne', log_div hL.ne' hv.ne', log_div hl.ne' hv.ne'] at ham
    calc
      _ = exp ((log L - log u) * p + (log L - log v) * (δ - p) +
          (log l - log v) * (1 - δ)) := by
        rw [hp']
        ring_nf
      _ ≤ _ := ham
      _ = (δ * L + (1 - δ) * l) / v - p * ((u - v) / v) * (L / u) := by
        field_simp
        ring
      _ ≤ (δ * L + (1 - δ) * l) / v - p * ((u - v) / v) :=
        sub_le_sub le_rfl (le_mul_of_one_le_right (by positivity) ((one_le_div hu).2 huL))
      _ = _ := by
        rw [hN, hp']
        field_simp
        ring

end PetzPinching
