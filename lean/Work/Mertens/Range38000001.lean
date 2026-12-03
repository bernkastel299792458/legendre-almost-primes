import Mertens.Range38000001Part000
import Mertens.Range38000001Part001
import Mertens.Range38000001Part002
import Mertens.Range34000001
namespace DusartWork.Range38000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 6165 mask 34000001 38000001 3506765802725735 3513953688771097 :=
  (Grid.join part000 (Grid.join part001 part002))

theorem initial : State 6165 mask 34000001 3506765802725735 := by
  have old := DusartWork.Range34000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 6165) (c := 5831) (by decide) (by decide) (by decide) (by decide), DusartWork.Range34000001.maskEq]
  exact old
theorem boundary : State 6165 mask 38000001 3513953688771097 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 38000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 34000001
  · exact DusartWork.Range34000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range38000001
