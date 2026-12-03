import Mertens.Range8000001Part000
import Mertens.Range8000001Part001
import Mertens.Range8000001Part002
import Mertens.Range8000001Part003
import Mertens.Range7000001
namespace DusartWork.Range8000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 2829 mask 7000001 8000001 3399193013720103 3408684941067764 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 part003))

theorem initial : State 2829 mask 7000001 3399193013720103 := by
  have old := DusartWork.Range7000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 2829) (c := 2646) (by decide) (by decide) (by decide) (by decide), DusartWork.Range7000001.maskEq]
  exact old
theorem boundary : State 2829 mask 8000001 3408684941067764 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 8000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 7000001
  · exact DusartWork.Range7000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range8000001
