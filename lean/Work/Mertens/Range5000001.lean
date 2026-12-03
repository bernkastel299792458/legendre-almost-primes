import Mertens.Range5000001Part000
import Mertens.Range5000001Part001
import Mertens.Range5000001Part002
import Mertens.Range5000001Part003
import Mertens.Range5000001Part004
import Mertens.Range5000001Part005
import Mertens.Range4000001
namespace DusartWork.Range5000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 2237 mask 4000001 5000001 3358484920266866 3374910880131819 :=
  (Grid.join (Grid.join part000 (Grid.join part001 part002)) (Grid.join part003 (Grid.join part004 part005)))

theorem initial : State 2237 mask 4000001 3358484920266866 := by
  have old := DusartWork.Range4000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 2237) (c := 2001) (by decide) (by decide) (by decide) (by decide), DusartWork.Range4000001.maskEq]
  exact old
theorem boundary : State 2237 mask 5000001 3374910880131819 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 5000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 4000001
  · exact DusartWork.Range4000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range5000001
