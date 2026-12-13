import PetzPinching.LimitFamily
import PetzPinching.PairedAMGM

/-!
# A common spectral weight for the antipodal expectations

`exists_paired_spectral_weight` writes the expectations of an ordered positive definite
observable and its logarithm as convex combinations with the same coefficients.
`paired_spectral_le` gives the resulting exponential bound for the observable.
`paired_sqrt_le` applies it at the antipodal phase to the square root of a faithful state.
-/

open Real Set
open scoped ComplexOrder
namespace PetzPinching

/-- The two spectral values straddle both diagonal entries. At relative phase π,
the upper spectral weight `δ` works for the observable and its logarithm simultaneously. -/
theorem exists_paired_spectral_weight (T : QubitObservable) (hT : T.mat.PosDef)
    {u v c p q r : ℝ} (hs : T.mat = sym u v c) (hvu : v ≤ u) (hc : 0 < c)
    (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) :
    ∃ L l : ℝ, 0 < l ∧ l < v ∧ u < L ∧ L + l = u + v ∧ L * l = u * v - c ^ 2 ∧
      ∃ δ ∈ Icc (0 : ℝ) 1, δ * L + (1 - δ) * l = p * u + q * v - 2 * r * c ∧
        p * (T.log.mat 0 0).re + q * (T.log.mat 1 1).re - 2 * r * (T.log.mat 0 1).re =
          δ * log L + (1 - δ) * log l := by
  have hv : 0 < v := by
    have hv' := (Complex.pos_iff.mp (hT.diag_pos (i := 1))).1
    rw [hs] at hv'
    exact hv'
  have hdet : 0 < u * v - c ^ 2 := by
    have hd := hT.det_pos
    rw [hs] at hd
    exact_mod_cast (show (0 : ℂ) < (u : ℂ) * v - (c : ℂ) ^ 2 by
      simpa [sym, Matrix.det_fin_two, sq] using hd)
  have hu := hv.trans_le hvu
  have hsum := add_pos hu hv
  let m := (u + v) / 2
  let e := (u - v) / (u + v)
  let h := 2 * c / (u + v)
  let κ := √(e ^ 2 + h ^ 2)
  have hm : 0 < m := half_pos hsum
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr hvu) hsum.le
  have hh : 0 < h := by unfold h; positivity
  have hκ : 0 < κ := sqrt_pos.mpr (by positivity)
  have hκ2 : κ ^ 2 = e ^ 2 + h ^ 2 := sq_sqrt (by positivity)
  have hu' : u = m * (1 + e) := by dsimp [m, e]; field_simp; ring
  have hv' : v = m * (1 - e) := by dsimp [m, e]; field_simp; ring
  have hc' : c = m * h := by dsimp [m, h]; field_simp
  have hs' : T.mat = sym (m * (1 + e)) (m * (1 - e)) (m * h) := by
    rw [hs, hu', hv', hc']
  obtain ⟨h₀, h₁, h₂⟩ := log_entries_normalized T hT hκ hκ2 hs'
  let L := m * (1 + κ)
  let l := m * (1 - κ)
  have ht : L + l = u + v := by
    dsimp [L, l, m]
    ring
  have hd : L * l = u * v - c ^ 2 := by
    rw [hu', hv', hc']
    dsimp [L, l]
    linear_combination -m ^ 2 * hκ2
  have heκ : e < κ := (sq_lt_sq₀ he hκ.le).mp (by
    rw [hκ2]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hh))
  have huL : u < L := by
    rw [hu']
    exact mul_lt_mul_of_pos_left (by linarith only [heκ]) hm
  have hlv : l < v := by linarith only [ht, huL]
  have hl : 0 < l := pos_of_mul_pos_right (hd.symm ▸ hdet) (hu.trans huL).le
  refine ⟨L, l, hl, hlv, huL, ht, hd, ?_⟩
  -- The second square keeps the estimate valid even when the upper weight vanishes.
  let z := (p - q) * e - 2 * r * h
  have hz : |z| ≤ κ := by
    have hunit : (p - q) ^ 2 + (2 * r) ^ 2 = 1 := by
      linear_combination (p + q + 1) * hpq + 4 * hr2
    have hid : z ^ 2 + ((p - q) * h + 2 * r * e) ^ 2 = κ ^ 2 := calc
      _ = ((p - q) ^ 2 + (2 * r) ^ 2) * (e ^ 2 + h ^ 2) := by dsimp [z]; ring
      _ = _ := by rw [hunit, one_mul, hκ2]
    rw [← sq_le_sq₀ (abs_nonneg z) hκ.le, sq_abs, ← hid]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let δ := (κ + z) / (2 * κ)
  have hδ : δ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hz
    exact ⟨div_nonneg (by linarith only [hlo]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith only [hhi])⟩
  refine ⟨δ, hδ, ?_, ?_⟩
  · rw [hu', hv', hc']
    dsimp [δ, z, L, l]
    rw [show q = 1 - p by linarith only [hpq]]
    field_simp
    ring
  · rw [h₀, h₁, h₂]
    dsimp [δ, z, L, l]
    rw [show q = 1 - p by linarith only [hpq]]
    field_simp
    ring

/-- The exponential of the centered antipodal log expectation is bounded by the larger
of the two paired arithmetic estimates. No upper cutoff on `c / v` is needed. -/
theorem paired_spectral_le (T : QubitObservable) (hT : T.mat.PosDef)
    {u v c p q r : ℝ} (hs : T.mat = sym u v c) (hvu : v ≤ u) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) :
    exp (p * (T.log.mat 0 0).re + q * (T.log.mat 1 1).re - 2 * r * (T.log.mat 0 1).re -
      p * log u - q * log v) ≤
      max (1 - 2 * (c / u * r) - q * (c / u) * (c / v - c / u)) (1 - 2 * r * (c / v)) := by
  obtain ⟨L, l, hl, hlv, huL, -, hd, δ, hδ, hN, hQ⟩ :=
    exists_paired_spectral_weight T hT hs hvu hc hpq hr2
  rw [hQ]
  exact paired_amgm_le hp.le hq.le hpq (hl.trans hlv) hvu hl huL.le hd hδ hN

/-- The paired estimate for the actual square root, with the antipodal expectation
written as the latitude quadratic form. -/
theorem paired_sqrt_le (B : QubitState) (hB : B.m.PosDef)
    {u v c p q r : ℝ} (hs : B.M.sqrt.mat = sym u v c) (hvu : v ≤ u) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : p + q = 1) (hr2 : r ^ 2 = p * q) :
    exp (quadratic B.M.sqrt.log p (-1) - p * log u - q * log v) ≤
      max (1 - 2 * (c / u * r) - q * (c / u) * (c / v - c / u)) (1 - 2 * r * (c / v)) := by
  have hroot : √p * √q = r := by
    rw [← sqrt_mul hp.le, ← hr2, sqrt_sq hr.le]
  have he : quadratic B.M.sqrt.log p (-1) =
      p * (B.M.sqrt.log.mat 0 0).re + q * (B.M.sqrt.log.mat 1 1).re -
        2 * r * (B.M.sqrt.log.mat 0 1).re := by
    rw [quadratic, show 1 - p = q by linarith only [hpq], mul_assoc 2 (√p) (√q), hroot]
    ring
  rw [he]
  exact paired_spectral_le _ (HermitianMat.sqrt_posDef hB) hs hvu hc hp hq hpq hr2

end PetzPinching
