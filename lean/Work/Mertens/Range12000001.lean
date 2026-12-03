import Mertens.Range12000001Part000
import Mertens.Range12000001Part001
import Mertens.Range12000001Part002
import Mertens.Range12000001Part003
import Mertens.Range10000001
namespace DusartWork.Range12000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 3465 mask 10000001 12000001 3424367574717467 3437043736007682 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 part003))

theorem initial : State 3465 mask 10000001 3424367574717467 := by
  have old := DusartWork.Range10000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 3465) (c := 3163) (by decide) (by decide) (by decide) (by decide), DusartWork.Range10000001.maskEq]
  exact old
theorem boundary : State 3465 mask 12000001 3437043736007682 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 12000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 10000001
  · exact DusartWork.Range10000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range12000001
