import Mertens.Range66000001Part000
import Mertens.Range66000001Part001
import Mertens.Range62000001
namespace DusartWork.Range66000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 8125 mask 62000001 66000001 3545101029324885 3549017069201593 :=
  (Grid.join part000 part001)

theorem initial : State 8125 mask 62000001 3545101029324885 := by
  have old := DusartWork.Range62000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 8125) (c := 7875) (by decide) (by decide) (by decide) (by decide), DusartWork.Range62000001.maskEq]
  exact old
theorem boundary : State 8125 mask 66000001 3549017069201593 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 66000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 62000001
  · exact DusartWork.Range62000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range66000001
