import PetzPinching.PairedSpectrum
import PetzPinching.PairedSquare

/-!
# The antipodal comparison for ordered qubit references

`antipodal_log_margin` bounds the physical slack difference below by a positive logarithmic
margin on each interior latitude, with no upper cutoff on the matched ratio.
`antipodalComparison_of_ordered` gives the resulting endpoint comparison.
-/

open Real Set
open scoped ComplexOrder
namespace PetzPinching

private theorem antipodal_difference (B : QubitState) (hB : B.m.PosDef) {u v c : ℝ}
    (hs : B.M.sqrt.mat = sym u v c) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let q := 1 - p
    let r := √(p * q)
    let a := c / u
    let s := c / v
    let V := (q - r * s) ^ 2 / (1 + s ^ 2)
    latitudeSlack B p (-1) - limitSlack s p (-1) =
      log ((p - a * r) ^ 2 / (1 + a ^ 2) + V) - log (p ^ 2 + V) +
        p * log (1 + a ^ 2) - 2 * (quadratic B.M.sqrt.log p (-1) - p * log u - q * log v) := by
  intro q r a s V
  obtain ⟨hu, hv, h₀, h₁⟩ := sqrt_sq_entries B hB hs
  have hr : r ^ 2 = p * q := sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hU : p * (p + a ^ 2 * q + 2 * a * r * (-1)) = (p - a * r) ^ 2 := by
    linear_combination -a ^ 2 * hr
  have hV : q * (s ^ 2 * p + q + 2 * s * r * (-1)) = (q - r * s) ^ 2 := by
    linear_combination -s ^ 2 * hr
  rw [latitudeSlack_eq_limitSlack_add B hB hs hp, overlap_eq B hs hu hv h₀ h₁ hp.1.le]
  rw [hU, hV, quadratic]
  ring

/-- The antipodal slack exceeds the matched limiting slack by at least the positive
Jensen gap for `1` and `1 + a²`, where `a` uses the first diagonal of the square root. -/
theorem antipodal_log_margin (B : QubitState) (hB : B.m.PosDef)
    (hg : 0 < B.m 0 1) (hd : weight B 1 ≤ weight B 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let a := (B.M.sqrt.mat 0 1).re / (B.M.sqrt.mat 0 0).re
    let M := log (1 + (1 - p) * a ^ 2) - (1 - p) * log (1 + a ^ 2)
    0 < M ∧ M ≤ latitudeSlack B p (-1) - limitSlack (matchedSigma B) p (-1) := by
  let u := (B.M.sqrt.mat 0 0).re
  let v := (B.M.sqrt.mat 1 1).re
  let c := (B.M.sqrt.mat 0 1).re
  have hco := lt_of_le_of_ne (sqrt_offDiag_nonneg B hB hg.le) (sqrt_nondiagonal B hg.ne').symm
  have hc : 0 < c := (Complex.pos_iff.mp hco).1
  have hs : B.M.sqrt.mat = sym u v c := eq_sym _ (Complex.pos_iff.mp hco).2.symm
  obtain ⟨hu, hv, h₀, h₁⟩ := sqrt_sq_entries B hB hs
  have hvu : v ≤ u := (sq_le_sq₀ hv.le hu.le).mp (by linarith only [hd, h₀, h₁])
  have has : c / u ≤ c / v := div_le_div_of_nonneg_left hc.le hv hvu
  have has1 : c / u * (c / v) < 1 := by
    rw [div_mul_div_comm, div_lt_one (mul_pos hu hv)]
    have hdet := (HermitianMat.sqrt_posDef hB).det_pos
    rw [hs] at hdet
    apply sub_pos.mp
    exact_mod_cast (show (0 : ℂ) < (u : ℂ) * v - (c : ℂ) * c by
      simpa [sym, Matrix.det_fin_two] using hdet)
  let q := 1 - p
  let r := √(p * q)
  have hq : 0 < q := sub_pos.mpr hp.2
  have hpq : p + q = 1 := by dsimp [q]; ring
  have hr : 0 < r := sqrt_pos.mpr (mul_pos hp.1 hq)
  have hr2 : r ^ 2 = p * q := sq_sqrt (mul_pos hp.1 hq).le
  have hub := paired_sqrt_le B hB hs hvu hc hp.1 hq hr hpq hr2
  let s := c / v
  let V := (q - r * s) ^ 2 / (1 + s ^ 2)
  have hV : (1 + s ^ 2) * V = (q - r * s) ^ 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hpos, hle⟩ := paired_log_margin hp.1 hq hr hpq hr2 (div_pos hc hu) has has1
    (exp_pos _) hub hV
  rw [log_exp] at hle
  exact ⟨hpos, hle.trans_eq (antipodal_difference B hB hs hp).symm⟩

/-- The comparison at `z = -1` is strict for all interior latitudes. -/
theorem limitSlack_neg_one_lt_latitudeSlack (B : QubitState) (hB : B.m.PosDef)
    (hg : 0 < B.m 0 1) (hd : weight B 1 ≤ weight B 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    limitSlack (matchedSigma B) p (-1) < latitudeSlack B p (-1) := by
  obtain ⟨hpos, hle⟩ := antipodal_log_margin B hB hg hd hp
  exact sub_pos.mp (hpos.trans_le hle)

/-- Ordered faithful references with positive real coherence satisfy the antipodal comparison. -/
theorem antipodalComparison_of_ordered (B : QubitState) (hB : B.m.PosDef)
    (hg : 0 < B.m 0 1) (hd : weight B 1 ≤ weight B 0) :
    AntipodalComparison B := by
  intro p hp
  exact (limitSlack_neg_one_lt_latitudeSlack B hB hg hd hp).le

end PetzPinching
