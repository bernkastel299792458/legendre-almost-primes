import Mertens.Range18000001Part000
import Mertens.Range18000001Part001
import Mertens.Range18000001Part002
import Mertens.Range18000001Part003
import Mertens.Range15000001
namespace DusartWork.Range18000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 4243 mask 15000001 18000001 3452343383698318 3464706661030105 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 part003))

theorem initial : State 4243 mask 15000001 3452343383698318 := by
  have old := DusartWork.Range15000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 4243) (c := 3873) (by decide) (by decide) (by decide) (by decide), DusartWork.Range15000001.maskEq]
  exact old
theorem boundary : State 4243 mask 18000001 3464706661030105 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 18000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 15000001
  · exact DusartWork.Range15000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range18000001
