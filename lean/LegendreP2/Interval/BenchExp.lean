import LegendreP2.Interval.Exp

/-! # A hundred-decimal kernel benchmark for the exponential (blueprint §5)

The endpoints are consecutive multiples of `10⁻¹⁰⁰`. The upper and lower
tests use ordinary kernel reduction of the same range-reduced Taylor solver.
-/

namespace LegendreP2.Interval

/-- Numerator of the lower decimal endpoint for `exp (-3/2)`. -/
def expNegNumerator : ℕ :=
  2231301601484298289332804707640125213421716293610793287438353187603251666313144411775637303325775907

set_option maxRecDepth 16384 in
#time theorem exp_neg_three_halves_100 :
    (expNegNumerator : ℝ) / 10 ^ 100 < Real.exp (-3 / 2) ∧
      Real.exp (-3 / 2) < ((expNegNumerator : ℝ) + 1) / 10 ^ 100 := by
  let J := expPoint 74 (-3 / 2)
  have h : (expNegNumerator : ℚ) / 10 ^ 100 < J.lo ∧
      J.hi < ((expNegNumerator : ℚ) + 1) / 10 ^ 100 := by decide +kernel
  have hx : Real.exp (-3 / 2) ∈ J := by
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      expPoint_sound 74 (-3 / 2)
  have hl := (Rat.cast_lt (K := ℝ)).mpr h.1
  have hu := (Rat.cast_lt (K := ℝ)).mpr h.2
  push_cast at hl hu
  exact ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩

end LegendreP2.Interval
