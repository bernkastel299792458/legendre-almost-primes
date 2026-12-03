import LegendreP2.Proofs.G27.BadCheck
import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Proofs.G08.EulerBridge
import LegendreP2.Primes.ProductGamma

/-! S8 §3 and S7 §4. Uniform enclosures of the strict odd Euler product
at a moving sieve endpoint with a rational lower bound on its logarithm. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton

def endpointRate (t : ℚ) : ℚ := if 23 ≤ t then 21/100 else if 11 ≤ t then 1 else 5/2

theorem endpointRate_sound (pe : LegendreInputs.PrimeEstimates) {t : ℚ} (ht : 7 ≤ t)
    {z : ℝ} (hz : 0 < z) (hl : (t:ℝ) ≤ Real.log z) :
    |LegendreInputs.Hleft z - LegendreInputs.center z| ≤ ((endpointRate t / t^3 : ℚ) : ℝ) := by
  have bound (s c : ℚ) (hs : s ≤ t) (hc : 0 ≤ c) (H : LegendreInputs.endpointBudget s c) :
      |LegendreInputs.Hleft z - LegendreInputs.center z| ≤ ((c/t^3 : ℚ):ℝ) := by
    have x := H z ((Real.exp_le_exp.mpr ((Rat.cast_le.mpr hs).trans hl)).trans_eq (Real.exp_log hz))
    have tp : (0:ℝ) < (t:ℝ) := Rat.cast_pos.mpr (by linarith)
    rw [Rat.cast_div, Rat.cast_pow]
    exact x.trans (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hc) (pow_pos tp 3)
      (pow_le_pow_left₀ tp.le hl 3))
  unfold endpointRate
  split_ifs with h23 h11
  · exact bound 23 (21/100) h23 (by norm_num) (by simpa using pe.h23)
  · exact bound 11 1 h11 (by norm_num) (by simpa using pe.h11)
  · exact bound 7 (5/2) ht (by norm_num) (by simpa using pe.h7)

def eulerLo (t : ℚ) : ℚ :=
  2*(1-endpointRate t/t^3)/(178110/100000)

def eulerHi (t : ℚ) : ℚ :=
  2*(Interval.expPoint 12 (endpointRate t/t^3 + 1/(2*(G27.badExpLower t-1)))).hi /
    (178104/100000)

theorem eulerBounds (pe : LegendreInputs.PrimeEstimates) {t : ℚ} (ht : 7 ≤ t)
    (htExp : 2 < G27.badExpLower t) {z : ℝ} (hz : 0 < z) (hl : (t:ℝ) ≤ Real.log z) :
    (eulerLo t : ℝ) ≤ Real.log z * oddEuler z ∧ Real.log z * oddEuler z ≤ (eulerHi t : ℝ) := by
  have zmin := (G27.badExpLower_sound t).trans ((Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hz))
  have zw : (2:ℝ) < (G27.badExpLower t:ℝ) := by exact_mod_cast htExp
  have z2 := zw.trans_le zmin
  have e := endpointRate_sound pe ht hz hl
  rw [G03.error_eq] at e
  obtain ⟨lower, upper⟩ := Primes.productNorm_enclosure (by linarith : 1 < z) e
  let err := endpointRate t/t^3
  have el := (Real.add_one_le_exp (-(err:ℝ))).trans lower
  have rem : 1/(2*(z-1)) ≤ 1/(2*((G27.badExpLower t:ℝ)-1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have eh := upper.trans (Real.exp_le_exp.mpr (add_le_add le_rfl rem))
  have up := (Interval.expPoint_sound 12 (err + 1/(2*(G27.badExpLower t-1)))).2
  push_cast only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
    Rat.cast_ofNat] at up
  have eu := eh.trans up
  have pos := mul_nonneg (Real.log_pos (by linarith : 1 < z)).le (Primes.V_pos z).le
  obtain ⟨gl,gu⟩ := Primes.exp_euler_bounds
  have lg := mul_le_mul_of_nonneg_right gl pos
  have ug := mul_le_mul_of_nonneg_right gu pos
  rw [G08.oddEuler_eq_two_mul_V z2]
  unfold productNorm at el eu
  change ((2*(1-err)/(178110/100000) : ℚ):ℝ) ≤ _ ∧
    _ ≤ ((2*(Interval.expPoint 12 (err+1/(2*(G27.badExpLower t-1)))).hi/(178104/100000) : ℚ):ℝ)
  push_cast only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
  constructor <;> nlinarith only [el, eu, lg, ug]

end LegendreP2.Proofs.H27a
