import LegendreP2.Skeleton.Prefix
import LegendreP2.Skeleton.Low
import LegendreP2.Skeleton.Bands

/-! Z of L0/BLUEPRINT.md §2. Finite witnesses up to 11789 and the S9, S8,
S7, S5 bands cover every positive natural. The target is the unchanged
definition in LegendreP2.Statement. -/
namespace LegendreP2.Skeleton
open LegendreInputs

theorem main (h : Dusart56) : LegendreAlmostPrime := by
  intro n hn
  by_cases small : n < 11790
  · exact prefixWitness n hn small
  have hL := seam_lower n (Nat.le_of_not_gt small)
  have primes := derive h
  by_cases atLow : logX n ≤ 130
  · exact s9 primes n hn hL atLow
  · exact upperRay primes n hn (le_of_not_ge atLow)

end LegendreP2.Skeleton
