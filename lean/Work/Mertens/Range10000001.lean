import Mertens.Range10000001Part000
import Mertens.Range10000001Part001
import Mertens.Range10000001Part002
import Mertens.Range10000001Part003
import Mertens.Range10000001Part004
import Mertens.Range10000001Part005
import Mertens.Range8000001
namespace DusartWork.Range10000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 3163 mask 8000001 10000001 3408684941067764 3424367574717467 :=
  (Grid.join (Grid.join part000 (Grid.join part001 part002)) (Grid.join part003 (Grid.join part004 part005)))

theorem initial : State 3163 mask 8000001 3408684941067764 := by
  have old := DusartWork.Range8000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 3163) (c := 2829) (by decide) (by decide) (by decide) (by decide), DusartWork.Range8000001.maskEq]
  exact old
theorem boundary : State 3163 mask 10000001 3424367574717467 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 10000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 8000001
  · exact DusartWork.Range8000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range10000001
