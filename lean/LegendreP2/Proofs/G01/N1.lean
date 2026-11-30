import LegendreP2.Skeleton.Numeric

/-! # N1 — the nonnegative exponential series (blueprint §2, C1)

The rational certificate stores exactly the finite sum in Mathlib's real lower bound.
-/

namespace LegendreP2.Proofs.G01
open LegendreP2.Skeleton

theorem expLowerSum_sound (t : ℚ) (terms : ℕ) (ht : 0 ≤ t) :
    (expLowerSum t terms : ℝ) ≤ Real.exp (t : ℝ) := by
  simpa [expLowerSum] using Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr ht) terms

end LegendreP2.Proofs.G01
