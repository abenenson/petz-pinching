import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Scalar inequalities behind the good polar cap

A real symmetric positive `2 × 2` matrix with diagonal `b0, b1` and coupling `c ≥ 0` has
eigenvalues `v, w > 0` with `v + w = b0 + b1` and `v * w = b0 * b1 - c ^ 2`. Every function of the
matrix is affine in it, and the affine map interpolates the function at `v` and `w`. This file
proves, purely over `ℝ`, the two estimates used for the polar cap:

* `cap_scalar`: on a latitude `p > 1/2` nearer to the heavier diagonal entry, the slack at the
  antipodal phase is at least `(1 - p) * log (p / (1 - p)) + log p`;
* `boundary_scalar`: at the boundary phase the recovered overlap is at least
  `p ^ 2 + (1 - p) ^ 2` times a geometric mean, which gives the slack of a diagonal reference.
-/

namespace PetzPinching

open Real

/-- A point between two reals is a convex combination of them. -/
theorem exists_bary {v w u : ℝ} (h : w < v) (hu : u ∈ Set.Icc w v) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ω ≤ 1 ∧ u = ω * v + (1 - ω) * w := by
  have hd : 0 < v - w := sub_pos.mpr h
  refine ⟨(u - w) / (v - w), div_nonneg (sub_nonneg.mpr hu.1) hd.le,
    (div_le_one hd).mpr (by linarith [hu.2]), ?_⟩
  field_simp
  ring

/-- Half the interpolant of `log` is below the logarithm of the interpolant of the square
root, which is positive. This is Jensen's inequality for the two-point spectral weights. -/
theorem half_chord_le_log_sqrt_chord {v w as bs al bl u : ℝ} (hw : 0 < w) (hwv : w ≤ v)
    (hsv : as * v + bs = √v) (hsw : as * w + bs = √w)
    (hlv : al * v + bl = log v) (hlw : al * w + bl = log w) (hu : u ∈ Set.Icc w v) :
    0 < as * u + bs ∧ (al * u + bl) / 2 ≤ log (as * u + bs) := by
  have hv : 0 < v := hw.trans_le hwv
  rcases hwv.eq_or_lt with h | h
  · have huw : u = w := le_antisymm (hu.2.trans h.ge) hu.1
    rw [huw, hsw, hlw, Real.log_sqrt hw.le]
    exact ⟨Real.sqrt_pos.mpr hw, le_rfl⟩
  · obtain ⟨ω, hω0, hω1, hu'⟩ := exists_bary h hu
    have hs : as * u + bs = ω * √v + (1 - ω) * √w := by
      rw [← hsv, ← hsw]
      linear_combination as * hu'
    have hl : al * u + bl = ω * log v + (1 - ω) * log w := by
      rw [← hlv, ← hlw]
      linear_combination al * hu'
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hv))
      (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hw)) hω0 (sub_nonneg.mpr hω1)
      (by ring : ω + (1 - ω) = 1)
    simp only [smul_eq_mul, Real.log_sqrt hv.le, Real.log_sqrt hw.le] at hc
    have hpos : 0 < ω * √v + (1 - ω) * √w := by
      rcases hω0.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using Real.sqrt_pos.mpr hw
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (Real.sqrt_pos.mpr hv))
          (mul_nonneg (sub_nonneg.mpr hω1) (Real.sqrt_nonneg _))
    rw [hs, hl]
    exact ⟨hpos, by linarith⟩

/-- `log ((1 + x) / (1 - x))` is star-shaped on `[0, 1)`: compare the odd power series
term by term. -/
theorem log_ratio_star {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (log (1 + x) - log (1 - x)) * y ≤ (log (1 + y) - log (1 - y)) * x := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hsx := (Real.hasSum_log_sub_log_of_abs_lt_one
    (show |x| < 1 by rw [abs_of_nonneg hx]; linarith)).mul_right y
  have hsy := (Real.hasSum_log_sub_log_of_abs_lt_one
    (show |y| < 1 by rw [abs_of_nonneg hy0]; exact hy)).mul_right x
  refine hasSum_le (fun k ↦ ?_) hsx hsy
  have h1 : x ^ (2 * k) ≤ y ^ (2 * k) := pow_le_pow_left₀ hx hxy _
  have hc : (0 : ℝ) ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * (x * y) := by positivity
  calc 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) * y
      = 2 * (1 / (2 * (k : ℝ) + 1)) * (x * y) * x ^ (2 * k) := by ring
    _ ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * (x * y) * y ^ (2 * k) :=
      mul_le_mul_of_nonneg_left h1 hc
    _ = 2 * (1 / (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1) * x := by ring

/-- The mean slope of `log` over an interval is at most its mean slope over a wider interval
with the same midpoint. -/
theorem log_sub_log_mul_le {v w b0 b1 : ℝ} (hw : 0 < w) (hb : b1 ≤ b0)
    (hsum : b0 + b1 = v + w) (hb1 : w ≤ b1) :
    (log b0 - log b1) * (v - w) ≤ (log v - log w) * (b0 - b1) := by
  have hb1' : 0 < b1 := hw.trans_le hb1
  have hb0' : 0 < b0 := hb1'.trans_le hb
  have hv : 0 < v := by linarith
  have hM : 0 < v + w := by linarith
  have key := log_ratio_star (x := (b0 - b1) / (v + w)) (y := (v - w) / (v + w))
    (div_nonneg (sub_nonneg.mpr hb) hM.le)
    (div_le_div_of_nonneg_right (by linarith) hM.le)
    (by rw [div_lt_one hM]; linarith)
  have e1 : 1 + (b0 - b1) / (v + w) = 2 * b0 / (v + w) := by
    field_simp
    linarith
  have e2 : 1 - (b0 - b1) / (v + w) = 2 * b1 / (v + w) := by
    field_simp
    linarith
  have e3 : 1 + (v - w) / (v + w) = 2 * v / (v + w) := by
    field_simp
    ring
  have e4 : 1 - (v - w) / (v + w) = 2 * w / (v + w) := by
    field_simp
    ring
  rw [e1, e2, e3, e4, Real.log_div (by positivity) hM.ne', Real.log_div (by positivity) hM.ne',
    Real.log_div (by positivity) hM.ne', Real.log_div (by positivity) hM.ne',
    Real.log_mul two_ne_zero hb0'.ne', Real.log_mul two_ne_zero hb1'.ne',
    Real.log_mul two_ne_zero hv.ne', Real.log_mul two_ne_zero hw.ne'] at key
  have h2 : (log b0 - log b1) * ((v - w) / (v + w)) * (v + w) =
      (log b0 - log b1) * (v - w) := by
    field_simp
  have h3 : (log v - log w) * ((b0 - b1) / (v + w)) * (v + w) =
      (log v - log w) * (b0 - b1) := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_right key hM.le
  linarith

/-- **The antipodal estimate in scalar form.** The left side is the universal lower bound for
the slack at the antipodal phase; the right side is that slack written with the entries of
the square root `as • B + bs` and of the logarithm `al • B + bl`. -/
theorem cap_scalar {v w b0 b1 c p as bs al bl : ℝ}
    (hv : 0 < v) (hw : 0 < w) (htr : v + w = b0 + b1) (hdet : v * w = b0 * b1 - c ^ 2)
    (hb : b1 ≤ b0) (hb1 : 0 < b1) (hc : 0 ≤ c) (hp : 1 / 2 < p) (hp1 : p < 1) (hal : 0 ≤ al)
    (hsv : as * v + bs = √v) (hsw : as * w + bs = √w)
    (hlv : al * v + bl = log v) (hlw : al * w + bl = log w) :
    (1 - p) * log (p / (1 - p)) + log p ≤
      log (p / b0 * ((as * b0 + bs) * √p - as * c * √(1 - p)) ^ 2 +
          (1 - p) / b1 * (as * c * √p - (as * b1 + bs) * √(1 - p)) ^ 2) -
        (p * (al * b0 + bl) + (1 - p) * (al * b1 + bl) - 2 * √p * √(1 - p) * (al * c)) -
        (p * log (p / b0) + (1 - p) * log ((1 - p) / b1)) := by
  wlog hwv : w ≤ v generalizing v w
  · exact this hw hv (by linarith) (by linarith) hsw hsv hlw hlv (le_of_not_ge hwv)
  have hb0 : 0 < b0 := hb1.trans_le hb
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < √p := Real.sqrt_pos.mpr hp0
  have ht0 : 0 < √(1 - p) := Real.sqrt_pos.mpr hq
  have hr2 : √p ^ 2 = p := Real.sq_sqrt hp0.le
  have htr' : √(1 - p) ≤ √p := Real.sqrt_le_sqrt (by linarith)
  have hlogr : log √p = log p / 2 := Real.log_sqrt hp0.le
  generalize √p = r at *
  generalize √(1 - p) = t at *
  -- the larger eigenvalue dominates both diagonal entries, within the coupling
  have hchar : (v - b0) * (v - b1) = c ^ 2 := by nlinarith
  have hvb1 : b1 ≤ v := by linarith
  have hvb0 : b0 ≤ v := by
    by_contra hcon
    push Not at hcon
    have h1 : (v - b0) * (v - b1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h3 : (v - b0) * (v - b1) = 0 := le_antisymm h1 (by rw [hchar]; positivity)
    rcases mul_eq_zero.mp h3 with h4 | h4 <;> linarith
  have hwb1 : w ≤ b1 := by linarith
  have hcw : c ≤ b0 - w := by
    have h : c ^ 2 ≤ (v - b1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hvb1) (sub_nonneg.mpr hb)]
    have := (le_abs_self _).trans (abs_le_of_sq_le_sq h (sub_nonneg.mpr hvb1))
    linarith
  -- the ratio `(B x)₀ / x₀` at the antipodal ket lies in the spectral interval
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = b0 - c * t / r := ⟨_, rfl⟩
  have hrξ : r * ξ = r * b0 - c * t := by
    rw [hξ]
    field_simp
  have hξv : ξ ≤ v := by
    have : 0 ≤ c * t / r := by positivity
    linarith
  have hξw : w ≤ ξ := by
    have : c * t / r ≤ c := by
      rw [div_le_iff₀ hr0]
      nlinarith
    linarith
  obtain ⟨hpos, hJ⟩ := half_chord_le_log_sqrt_chord hw hwv hsv hsw hlv hlw ⟨hξw, hξv⟩
  have hX0 : (as * b0 + bs) * r - as * c * t = r * (as * ξ + bs) := by
    linear_combination (-as) * hrξ
  -- drop the second pinching outcome from the recovered overlap
  have hF : p / b0 * (r * (as * ξ + bs)) ^ 2 ≤
      p / b0 * ((as * b0 + bs) * r - as * c * t) ^ 2 +
        (1 - p) / b1 * (as * c * r - (as * b1 + bs) * t) ^ 2 := by
    rw [hX0]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hq.le hb1.le) (sq_nonneg _))
  have hFpos : 0 < p / b0 * (r * (as * ξ + bs)) ^ 2 := by positivity
  have hlogF := Real.log_le_log hFpos hF
  have hexp : log (p / b0 * (r * (as * ξ + bs)) ^ 2) =
      log p - log b0 + log p + 2 * log (as * ξ + bs) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hp0.ne' hb0.ne',
      Real.log_pow, Real.log_mul hr0.ne' hpos.ne', hlogr]
    push_cast
    ring
  rw [hexp] at hlogF
  -- the two diagonal entries against the slope of the interpolant
  have hslope : log b0 - log b1 ≤ al * (b0 - b1) := by
    have hs := log_sub_log_mul_le hw hb htr.symm hwb1
    have hal' : al * (v - w) = log v - log w := by linear_combination hlv - hlw
    rcases hwv.eq_or_lt with h | h
    · have e : b0 = b1 := by linarith
      rw [e]
      simp
    · rw [← hal'] at hs
      exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr h)
  -- the spectral weight comparison
  have hD0 : 0 ≤ r * (ξ - (p * b0 + (1 - p) * b1 - 2 * r * t * c) - (1 - p) * (b0 - b1)) := by
    have e : r * (ξ - (p * b0 + (1 - p) * b1 - 2 * r * t * c) - (1 - p) * (b0 - b1)) =
        c * t * (2 * p - 1) := by
      linear_combination hrξ + (2 * t * c) * hr2
    rw [e]
    exact mul_nonneg (mul_nonneg hc ht0.le) (by linarith)
  have hD := mul_nonneg hal (nonneg_of_mul_nonneg_right hD0 hr0)
  have hm := mul_le_mul_of_nonneg_left hslope hq.le
  rw [Real.log_div hp0.ne' hq.ne', Real.log_div hp0.ne' hb0.ne', Real.log_div hq.ne' hb1.ne']
  linarith only [hlogF, hJ, hm, hD]

/-- The mirror image of `cap_scalar`: latitudes nearer to the other pole when `b0 ≤ b1`. -/
theorem cap_scalar_south {v w b0 b1 c p as bs al bl : ℝ}
    (hv : 0 < v) (hw : 0 < w) (htr : v + w = b0 + b1) (hdet : v * w = b0 * b1 - c ^ 2)
    (hb : b0 ≤ b1) (hb0 : 0 < b0) (hc : 0 ≤ c) (hp : 0 < p) (hp1 : p < 1 / 2) (hal : 0 ≤ al)
    (hsv : as * v + bs = √v) (hsw : as * w + bs = √w)
    (hlv : al * v + bl = log v) (hlw : al * w + bl = log w) :
    p * log ((1 - p) / p) + log (1 - p) ≤
      log (p / b0 * ((as * b0 + bs) * √p - as * c * √(1 - p)) ^ 2 +
          (1 - p) / b1 * (as * c * √p - (as * b1 + bs) * √(1 - p)) ^ 2) -
        (p * (al * b0 + bl) + (1 - p) * (al * b1 + bl) - 2 * √p * √(1 - p) * (al * c)) -
        (p * log (p / b0) + (1 - p) * log ((1 - p) / b1)) := by
  have key := cap_scalar hv hw (by linarith : v + w = b1 + b0)
    (by linarith : v * w = b1 * b0 - c ^ 2) hb hb0 hc (by linarith : 1 / 2 < 1 - p)
    (by linarith : 1 - p < 1) hal hsv hsw hlv hlw
  rw [sub_sub_cancel] at key
  have e : p / b0 * ((as * b0 + bs) * √p - as * c * √(1 - p)) ^ 2 +
      (1 - p) / b1 * (as * c * √p - (as * b1 + bs) * √(1 - p)) ^ 2 =
      (1 - p) / b1 * ((as * b1 + bs) * √(1 - p) - as * c * √p) ^ 2 +
        p / b0 * (as * c * √(1 - p) - (as * b0 + bs) * √p) ^ 2 := by ring
  rw [e]
  linarith only [key]

/-- **The boundary estimate in scalar form.** With `a, b, c` the entries of the square root,
the recovered overlap at the boundary phase is at least `p ^ 2 + (1 - p) ^ 2` times the
`p`-weighted geometric mean of `a ^ 2 / b0` and `b ^ 2 / b1`. -/
theorem boundary_scalar {a b c b0 b1 p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : a ^ 2 + c ^ 2 = b0) (h1 : b ^ 2 + c ^ 2 = b1) (hp : 0 < p) (hp1 : p < 1) :
    log (p ^ 2 + (1 - p) ^ 2) + p * (2 * log a - log b0) + (1 - p) * (2 * log b - log b1) ≤
      log (p * (p / b0 * a ^ 2) + (1 - p) * ((1 - p) / b1 * b ^ 2) +
        (p * ((1 - p) / b1) + (1 - p) * (p / b0)) * c ^ 2) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hb0 : 0 < b0 := by rw [← h0]; positivity
  have hb1 : 0 < b1 := by rw [← h1]; positivity
  have hX : 0 < a ^ 2 / b0 := by positivity
  have hY : 0 < b ^ 2 / b1 := by positivity
  have hX1 : a ^ 2 / b0 ≤ 1 := (div_le_one hb0).mpr (by nlinarith [sq_nonneg c])
  have hY1 : b ^ 2 / b1 ≤ 1 := (div_le_one hb1).mpr (by nlinarith [sq_nonneg c])
  have hcX : c ^ 2 / b0 = 1 - a ^ 2 / b0 := by
    field_simp
    linarith
  have hcY : c ^ 2 / b1 = 1 - b ^ 2 / b1 := by
    field_simp
    linarith
  -- the overlap dominates the product of the collision term and the arithmetic mean
  have hov : (p ^ 2 + (1 - p) ^ 2) * (p * (a ^ 2 / b0) + (1 - p) * (b ^ 2 / b1)) ≤
      p * (p / b0 * a ^ 2) + (1 - p) * ((1 - p) / b1 * b ^ 2) +
        (p * ((1 - p) / b1) + (1 - p) * (p / b0)) * c ^ 2 := by
    have e : p * (p / b0 * a ^ 2) + (1 - p) * ((1 - p) / b1 * b ^ 2) +
        (p * ((1 - p) / b1) + (1 - p) * (p / b0)) * c ^ 2 =
        p ^ 2 * (a ^ 2 / b0) + (1 - p) ^ 2 * (b ^ 2 / b1) +
          p * (1 - p) * (c ^ 2 / b1) + (1 - p) * p * (c ^ 2 / b0) := by ring
    rw [e, hcX, hcY]
    have h2 : 0 ≤ 2 * p * (1 - p) *
        ((1 - p) * (1 - a ^ 2 / b0) + p * (1 - b ^ 2 / b1)) :=
      mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg hq.le (by linarith)) (mul_nonneg hp.le (by linarith)))
    nlinarith only [h2]
  have hmean : 0 < p * (a ^ 2 / b0) + (1 - p) * (b ^ 2 / b1) := by positivity
  have hsq : 0 < p ^ 2 + (1 - p) ^ 2 := by positivity
  have hlog := Real.log_le_log (mul_pos hsq hmean) hov
  rw [Real.log_mul hsq.ne' hmean.ne'] at hlog
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hX) (Set.mem_Ioi.mpr hY)
    hp.le hq.le (by ring : p + (1 - p) = 1)
  simp only [smul_eq_mul, Real.log_div (pow_ne_zero 2 ha.ne') hb0.ne',
    Real.log_div (pow_ne_zero 2 hb.ne') hb1.ne', Real.log_pow] at hc
  push_cast at hc
  linarith only [hlog, hc]

/-- The universal lower bound for the antipodal slack is nonnegative on `[19/25, 1)`. -/
theorem capSlack_nonneg {p : ℝ} (hp : 19 / 25 ≤ p) (hp1 : p < 1) :
    0 ≤ (1 - p) * log (p / (1 - p)) + log p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hp0 : 0 < p := by linarith
  have hlp : 1 - p⁻¹ ≤ log p := Real.one_sub_inv_le_log_of_pos hp0
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rcases le_or_gt (4 / 5) p with h | h
  · -- `p / (1 - p) ≥ 4` and `log 4 > 5/4 ≥ 1 / p`
    have hr : log 4 ≤ log (p / (1 - p)) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hq]; linarith)
    have hinv : p⁻¹ ≤ 5 / 4 := by
      rw [inv_le_comm₀ hp0 (by norm_num)]
      norm_num
      linarith
    have h1 : (1 - p) * p⁻¹ = p⁻¹ - 1 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hinv hq.le
    have h3 := mul_le_mul_of_nonneg_left hr hq.le
    nlinarith only [h1, h2, h3, hlp, h4, Real.log_two_gt_d9, hq]
  · -- on `[19/25, 4/5)` compare with the value at `19/25` along the tangent of `log`
    have hL : log (19 / 6) ≤ 5 / 4 := by
      have e : (19 / 6 : ℝ) = 4 * (19 / 24) := by norm_num
      have h24 : log (19 / 24 : ℝ) ≤ 19 / 24 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      rw [e, Real.log_mul (by norm_num) (by norm_num), h4]
      linarith [Real.log_two_lt_d9]
    have h0 : 0 ≤ 6 * log (19 / 6 : ℝ) + 25 * log (19 / 25 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (19 / 6) ^ 6 * (19 / 25) ^ 25 := by norm_num
      have h2 := Real.log_nonneg h1
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    have hr : log (19 / 6 : ℝ) ≤ log (p / (1 - p)) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hq]; linarith)
    have hp25 : 1 - (19 / 25 : ℝ) / p ≤ log (p / (19 / 25)) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < p / (19 / 25) by positivity)
      rwa [inv_div] at this
    rw [Real.log_div hp0.ne' (by norm_num)] at hp25
    have hpinv : (5 : ℝ) / 4 * (p - 19 / 25) ≤ 1 - 19 / 25 / p := by
      have e : 1 - 19 / 25 / p = (p - 19 / 25) / p := by
        field_simp
      rw [e, le_div_iff₀ hp0]
      nlinarith only [h, hp]
    have h3 := mul_le_mul_of_nonneg_left hr hq.le
    nlinarith only [h3, hp25, hpinv, hL, h0, hp, h]

end PetzPinching
