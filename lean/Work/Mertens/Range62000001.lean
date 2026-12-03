import Mertens.Range62000001Part000
import Mertens.Range62000001Part001
import Mertens.Range58000001
namespace DusartWork.Range62000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 7875 mask 58000001 62000001 3540909774634332 3545101029324885 :=
  (Grid.join part000 part001)

theorem initial : State 7875 mask 58000001 3540909774634332 := by
  have old := DusartWork.Range58000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 7875) (c := 7616) (by decide) (by decide) (by decide) (by decide), DusartWork.Range58000001.maskEq]
  exact old
theorem boundary : State 7875 mask 62000001 3545101029324885 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 62000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 58000001
  · exact DusartWork.Range58000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range62000001
