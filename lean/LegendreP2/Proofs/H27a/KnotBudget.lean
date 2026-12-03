import LegendreP2.Proofs.H27a.Euler
import LegendreP2.Proofs.H27a.SmallGrid
import LegendreP2.Proofs.G03.FiniteRecip

/-! S8 §3. A reciprocal-prime error on the whole ray from a moving knot.
The additional range [90,1100] covers the knots below the first G03 tier. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton

def knotErr (t : ℚ) : ℚ := (if 7 ≤ t then endpointRate t else 4)/t^3

theorem knotErr_sound (pe : LegendreInputs.PrimeEstimates) {t : ℚ} (ht : 9/2 ≤ t)
    {z : ℝ} (hz : 0 < z) (hl : (t:ℝ) ≤ Real.log z) :
    |LegendreInputs.Hleft z - LegendreInputs.center z| ≤ (knotErr t:ℝ) := by
  unfold knotErr
  split_ifs with h7
  · exact endpointRate_sound pe h7 hz hl
  have tp : (0:ℝ) < (t:ℝ) := Rat.cast_pos.mpr (by linarith)
  have t45 : (9/2:ℝ) ≤ (t:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr ht
  have low : (90:ℝ) ≤ Real.exp (9/2) := by
    have h : (90:ℚ) ≤ G27.badExpLower (9/2) := by decide +kernel
    simpa using ((Rat.cast_le (K:=ℝ)).mpr h).trans (G27.badExpLower_sound (9/2))
  have high : Real.exp 7 ≤ (1100:ℝ) := by
    have h : (Interval.expPoint 16 7).hi ≤ 1100 := by decide +kernel
    exact_mod_cast (Interval.expPoint_sound 16 7).2.trans (Rat.cast_le.mpr h)
  have z90 := low.trans ((Real.exp_le_exp.mpr (t45.trans hl)).trans_eq (Real.exp_log hz))
  push_cast only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
    (pow_pos tp 3) (pow_le_pow_left₀ tp.le hl 3))
  by_cases hh : Real.exp 7 ≤ z
  · apply (pe.h7 z hh).trans
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg (tp.le.trans hl) 3)
  · rw [G03.error_eq]
    exact smallGrid z z90 ((le_of_not_ge hh).trans high)
      (by simpa [Primes.gridMLo] using G03.mertens_bounds.1)
      (by simpa [Primes.gridMHi] using G03.mertens_bounds.2)

end LegendreP2.Proofs.H27a
