import Mertens.Range15000001Part000
import Mertens.Range15000001Part001
import Mertens.Range15000001Part002
import Mertens.Range15000001Part003
import Mertens.Range15000001Part004
import Mertens.Range15000001Part005
import Mertens.Range12000001
namespace DusartWork.Range15000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 3873 mask 12000001 15000001 3437043736007682 3452343383698318 :=
  (Grid.join (Grid.join part000 (Grid.join part001 part002)) (Grid.join part003 (Grid.join part004 part005)))

theorem initial : State 3873 mask 12000001 3437043736007682 := by
  have old := DusartWork.Range12000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 3873) (c := 3465) (by decide) (by decide) (by decide) (by decide), DusartWork.Range12000001.maskEq]
  exact old
theorem boundary : State 3873 mask 15000001 3452343383698318 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 15000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 12000001
  · exact DusartWork.Range12000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range15000001
