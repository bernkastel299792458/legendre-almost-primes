import Mertens.Range4000001Part000
import Mertens.Range4000001Part001
import Mertens.Range4000001Part002
import Mertens.Range4000001Part003
import Mertens.Range4000001Part004
import Mertens.Range4000001Part005
import Mertens.Range4000001Part006
import Mertens.Range4000001Part007
import Mertens.Range4000001Part008
import Mertens.Range4000001Part009
import Mertens.Range4000001Part010
import Mertens.Range3000001
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 2001 mask 3000001 4000001 3336989027051409 3358484920266866 :=
  (Grid.join (Grid.join (Grid.join part000 part001) (Grid.join part002 (Grid.join part003 part004))) (Grid.join (Grid.join part005 (Grid.join part006 part007)) (Grid.join part008 (Grid.join part009 part010))))

theorem initial : State 2001 mask 3000001 3336989027051409 := by
  have old := DusartWork.Range3000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 2001) (c := 1733) (by decide) (by decide) (by decide) (by decide), DusartWork.Range3000001.maskEq]
  exact old
theorem boundary : State 2001 mask 4000001 3358484920266866 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 4000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 3000001
  · exact DusartWork.Range3000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range4000001
