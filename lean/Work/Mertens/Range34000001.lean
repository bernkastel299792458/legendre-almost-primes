import Mertens.Range34000001Part000
import Mertens.Range34000001Part001
import Mertens.Range34000001Part002
import Mertens.Range30000001
namespace DusartWork.Range34000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 5831 mask 30000001 34000001 3498608582020130 3506765802725735 :=
  (Grid.join part000 (Grid.join part001 part002))

theorem initial : State 5831 mask 30000001 3498608582020130 := by
  have old := DusartWork.Range30000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 5831) (c := 5478) (by decide) (by decide) (by decide) (by decide), DusartWork.Range30000001.maskEq]
  exact old
theorem boundary : State 5831 mask 34000001 3506765802725735 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 34000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 30000001
  · exact DusartWork.Range30000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range34000001
