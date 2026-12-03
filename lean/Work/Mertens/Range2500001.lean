import Mertens.Range2500001Part000
import Mertens.Range2500001Part001
import Mertens.Range2500001Part002
import Mertens.Range2500001Part003
import Mertens.Range2500001Part004
import Mertens.Range2500001Part005
import Mertens.Range2500001Part006
import Mertens.Range2500001Part007
import Mertens.Range2500001Part008
import Mertens.Range2500001Part009
import Mertens.Range2500001Part010
import Mertens.Range2500001Part011
import Mertens.Range2500001Part012
import Mertens.Range2500001Part013
import Mertens.Range2300001
namespace DusartWork.Range2500001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 1582 mask 2300001 2500001 3316766681080669 3323131984436817 :=
  (Grid.join (Grid.join (Grid.join part000 (Grid.join part001 part002)) (Grid.join (Grid.join part003 part004) (Grid.join part005 part006))) (Grid.join (Grid.join part007 (Grid.join part008 part009)) (Grid.join (Grid.join part010 part011) (Grid.join part012 part013))))

theorem initial : State 1582 mask 2300001 3316766681080669 := by
  have old := DusartWork.Range2300001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 1582) (c := 1517) (by decide) (by decide) (by decide) (by decide), DusartWork.Range2300001.maskEq]
  exact old
theorem boundary : State 1582 mask 2500001 3323131984436817 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 2500001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 2300001
  · exact DusartWork.Range2300001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range2500001
