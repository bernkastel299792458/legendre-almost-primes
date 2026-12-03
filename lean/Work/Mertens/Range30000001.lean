import Mertens.Range30000001Part000
import Mertens.Range30000001Part001
import Mertens.Range30000001Part002
import Mertens.Range26000001
namespace DusartWork.Range30000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 5478 mask 26000001 30000001 3489209294878836 3498608582020130 :=
  (Grid.join part000 (Grid.join part001 part002))

theorem initial : State 5478 mask 26000001 3489209294878836 := by
  have old := DusartWork.Range26000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 5478) (c := 5100) (by decide) (by decide) (by decide) (by decide), DusartWork.Range26000001.maskEq]
  exact old
theorem boundary : State 5478 mask 30000001 3498608582020130 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 30000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 26000001
  · exact DusartWork.Range26000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range30000001
