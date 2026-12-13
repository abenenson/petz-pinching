import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Paired square estimate at the antipodal phase

The two spectral weight orders give different bounds on the exponential factor `η`.
`paired_square_le` bounds the square of `p * η` using the larger of these two bounds.
`paired_overlap_le` then compares the overlaps without division by either amplitude.
`paired_log_margin` gives a positive lower bound for the resulting log difference.
-/

namespace PetzPinching

private theorem paired_max_le {q r a s : ℝ} (hq : 0 < q) (hr : 0 < r) (ha : 0 < a)
    (has : a ≤ s) :
    max (1 - 2 * (a * r) - q * a * (s - a)) (1 - 2 * r * s) ≤ 1 - 2 * (a * r) := by
  exact max_le (sub_le_self _ (mul_nonneg (mul_pos hq ha).le (sub_nonneg.mpr has)))
    (by linarith only [mul_le_mul_of_nonneg_right has hr.le])

/-- The paired spectral bound controls the first amplitude even when either outcome vanishes. -/
theorem paired_square_le {p q r a s η V : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) (ha : 0 < a) (has : a ≤ s) (has1 : a * s < 1)
    (hη : 0 < η) (hub : η ≤ max (1 - 2 * (a * r) - q * a * (s - a)) (1 - 2 * r * s))
    (hV : (1 + s ^ 2) * V = (q - r * s) ^ 2) :
    (1 + q * a ^ 2) * (p * η) ^ 2 ≤
      (p - a * r) ^ 2 + (1 + q * a ^ 2) * (1 - η) * V := by
  let m := a * r
  let D := p - m
  let R := q - r * s
  let H := 1 + q * a ^ 2
  let J := 1 - 2 * m - q * a * (s - a)
  let K := 1 - 2 * r * s
  change η ≤ max J K at hub
  change H * (p * η) ^ 2 ≤ D ^ 2 + H * (1 - η) * V
  have hm : 0 < m := mul_pos ha hr
  have hbound : η ≤ 1 - 2 * m := hub.trans (paired_max_le hq hr ha has)
  have hm1 : 0 ≤ 1 - m := by linarith only [hbound, hη]
  have hH : 0 < H := by unfold H; positivity
  have hv : 0 ≤ V := nonneg_of_mul_nonneg_right (hV.symm ▸ sq_nonneg _) (by positivity)
  have hx := mul_pos hp hη
  have hJ : p * J = (1 - m) * D + m * R := by
    dsimp [J, D, R, m]
    linear_combination -(a * r) * hpq + a * (s - a) * hr2
  have hrD : r * D = p * (r - q * a) := by
    dsimp [D, m]
    linear_combination -a * hr2
  rcases le_or_gt 0 D with hD | hD
  · -- Here J dominates K. Truncating R at zero keeps the square estimate valid for either sign.
    have hqa : 0 ≤ r - q * a :=
      nonneg_of_mul_nonneg_right (hrD ▸ mul_nonneg hr.le hD) hp
    have hKJ : K ≤ J := by
      have h : J - K = (s - a) * (2 * r - q * a) := by dsimp [J, K, m]; ring
      rw [← sub_nonneg, h]
      exact mul_nonneg (sub_nonneg.mpr has) (by linarith only [hr, hqa])
    have hηJ : η ≤ J := by rwa [max_eq_left hKJ] at hub
    have hHm : H * (1 - m) ≤ 1 := by
      have h : H ≤ 1 + m := by
        dsimp [H, m]
        linarith only [mul_nonneg ha.le hqa]
      exact (mul_le_mul_of_nonneg_right h hm1).trans (by linarith only [sq_nonneg m])
    have hx' : p * η ≤ (1 - m) * D + m * max R 0 := by
      apply (mul_le_mul_of_nonneg_left hηJ hp.le).trans
      rw [hJ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left R 0) hm.le)
    have hR : m * (max R 0) ^ 2 ≤ (1 - η) * V := by
      rcases le_total R 0 with h | h
      · rw [max_eq_right h, sq, mul_zero, mul_zero]
        exact mul_nonneg (by linarith only [hbound, hm]) hv
      · have hW : m * (1 + s ^ 2) ≤ 1 - η := by
          have he : 1 - J - m * (1 + s ^ 2) = a * (r - q * a + s * R) := by
            dsimp [J, m, R]
            ring
          have hn := mul_nonneg ha.le (add_nonneg hqa (mul_nonneg (ha.le.trans has) h))
          linarith only [he, hn, hηJ]
        rw [max_eq_left h, show R ^ 2 = (1 + s ^ 2) * V from hV.symm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hW hv
    have hsq : (p * η) ^ 2 ≤ (1 - m) * D ^ 2 + m * (max R 0) ^ 2 := by
      apply ((sq_le_sq₀ hx.le (hx.le.trans hx')).2 hx').trans
      linarith only [mul_nonneg (mul_nonneg hm.le hm1) (sq_nonneg (D - max R 0))]
    calc
      _ ≤ H * ((1 - m) * D ^ 2 + (1 - η) * V) :=
        mul_le_mul_of_nonneg_left (hsq.trans (add_le_add le_rfl hR)) hH.le
      _ ≤ _ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc H (1 - η)]
        exact add_le_add (mul_le_of_le_one_left (sq_nonneg D) hHm) le_rfl
  · -- Both spectral rows now give the same upper bound mR after multiplication by p.
    have hpm : p < m := sub_neg.mp hD
    have hrqa : r < q * a := by
      by_contra! h
      linarith only [hrD, mul_neg_of_pos_of_neg hr hD, mul_nonneg hp.le (sub_nonneg.mpr h)]
    have hs := ha.trans_le has
    have hrs : r * s < q := calc
      _ < q * a * s := mul_lt_mul_of_pos_right hrqa hs
      _ = q * (a * s) := mul_assoc _ _ _
      _ < q := mul_lt_of_lt_one_right hq has1
    have hR : 0 < R := sub_pos.mpr hrs
    have hx' : p * η ≤ m * R := by
      rcases le_max_iff.mp hub with h | h
      · apply (mul_le_mul_of_nonneg_left h hp.le).trans
        rw [hJ]
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hm1 hD.le)
      · have hms : m ≤ r * s := by
          rw [mul_comm r s]
          exact mul_le_mul_of_nonneg_right has hr.le
        have hKR : K ≤ R := by
          dsimp [K, R]
          linarith only [hpq, hpm, hms]
        exact (mul_le_mul_of_nonneg_left (h.trans hKR) hp.le).trans
          (mul_le_mul_of_nonneg_right hpm.le hR.le)
    have hW : m * (1 + s ^ 2) ≤ 2 := by
      have h : a * s * (r * s) ≤ r * s :=
        mul_le_of_le_one_left (mul_pos hr hs).le has1.le
      have he : m * (1 + s ^ 2) = m + a * s * (r * s) := by dsimp [m]; ring
      linarith only [he, h, hm1, hrs, hpq, hp]
    have hsq : (p * η) ^ 2 ≤ (1 - η) * V := calc
      _ ≤ (m * R) ^ 2 := (sq_le_sq₀ hx.le (hx.le.trans hx')).2 hx'
      _ = m * (m * (1 + s ^ 2)) * V := by
        rw [mul_pow, show R ^ 2 = (1 + s ^ 2) * V from hV.symm]
        ring
      _ ≤ (1 - η) * V := mul_le_mul_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left hW hm.le, hbound]) hv
    rw [mul_assoc H (1 - η)]
    exact (mul_le_mul_of_nonneg_left hsq hH.le).trans (le_add_of_nonneg_left (sq_nonneg D))

/-- At the antipodal phase the two overlaps are `D² / (1 + a²) + V` and `p² + V`,
where `D = p - a * r`. This is their comparison after clearing the denominator. -/
theorem paired_overlap_le {p q r a s η V : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) (ha : 0 < a) (has : a ≤ s) (has1 : a * s < 1)
    (hη : 0 < η) (hub : η ≤ max (1 - 2 * (a * r) - q * a * (s - a)) (1 - 2 * r * s))
    (hV : (1 + s ^ 2) * V = (q - r * s) ^ 2) :
    (1 + q * a ^ 2) * η ^ 2 * (p ^ 2 + V) ≤
      (p - a * r) ^ 2 + (1 + a ^ 2) * V := by
  have hsq := paired_square_le hp hq hr hpq hr2 ha has has1 hη hub hV
  have hv : 0 ≤ V := nonneg_of_mul_nonneg_right (hV.symm ▸ sq_nonneg _) (by positivity)
  have hη1 : η ≤ 1 :=
    (hub.trans (paired_max_le hq hr ha has)).trans (sub_le_self _ (by positivity))
  have hη2 : η ^ 2 ≤ η := by rw [sq]; exact mul_le_of_le_one_left hη.le hη1
  have hH : 0 < 1 + q * a ^ 2 := by positivity
  have hHC : 1 + q * a ^ 2 ≤ 1 + a ^ 2 :=
    add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg a) (by linarith only [hpq, hp]))
  calc
    _ ≤ (p - a * r) ^ 2 + (1 + q * a ^ 2) * V := by
      linarith only [hsq, mul_le_mul_of_nonneg_left hη2 (mul_nonneg hH.le hv)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hHC hv)

open Real

/-- The antipodal log difference is at least the strictly positive Jensen gap
for the diagonal factors `1` and `1 + a²`, with respective weights `p` and `q`. -/
theorem paired_log_margin {p q r a s η V : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) (ha : 0 < a) (has : a ≤ s) (has1 : a * s < 1)
    (hη : 0 < η) (hub : η ≤ max (1 - 2 * (a * r) - q * a * (s - a)) (1 - 2 * r * s))
    (hV : (1 + s ^ 2) * V = (q - r * s) ^ 2) :
    0 < log (1 + q * a ^ 2) - q * log (1 + a ^ 2) ∧
    log (1 + q * a ^ 2) - q * log (1 + a ^ 2) ≤
      log ((p - a * r) ^ 2 / (1 + a ^ 2) + V) - log (p ^ 2 + V) +
        p * log (1 + a ^ 2) - 2 * log η := by
  let C := 1 + a ^ 2
  let H := 1 + q * a ^ 2
  let X := (p - a * r) ^ 2 / C + V
  let Y := p ^ 2 + V
  change 0 < log H - q * log C ∧ log H - q * log C ≤ log X - log Y + p * log C - 2 * log η
  have hC1 : 1 < C := lt_add_of_pos_right _ (sq_pos_of_pos ha)
  have hC := zero_lt_one.trans hC1
  constructor
  · have he : p * 1 + q * C = H := by
      dsimp [C, H]
      linarith only [hpq]
    have hj := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr hC) hC1.ne hp hq hpq
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, he] at hj
    exact sub_pos.mpr hj
  · have hv : 0 ≤ V := nonneg_of_mul_nonneg_right (hV.symm ▸ sq_nonneg _) (by positivity)
    have hH : 0 < H := by unfold H; positivity
    have hY : 0 < Y := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) hv
    have hmain : H * η ^ 2 * Y ≤ C * X := by
      unfold X
      rw [mul_add C, mul_div_cancel₀ _ hC.ne']
      exact paired_overlap_le hp hq hr hpq hr2 ha has has1 hη hub hV
    have hl : 0 < H * η ^ 2 * Y := by positivity
    have hX := pos_of_mul_pos_right (hl.trans_le hmain) hC.le
    have hlog := log_le_log hl hmain
    rw [log_mul (by positivity) hY.ne', log_mul hH.ne' (by positivity), log_pow,
      log_mul hC.ne' hX.ne'] at hlog
    push_cast at hlog
    linarith only [hlog, congrArg (fun t ↦ t * log C) hpq]

end PetzPinching
