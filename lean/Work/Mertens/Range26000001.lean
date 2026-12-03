import Mertens.Range26000001Part000
import Mertens.Range26000001Part001
import Mertens.Range26000001Part002
import Mertens.Range26000001Part003
import Mertens.Range22000001
namespace DusartWork.Range26000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 5100 mask 22000001 26000001 3478145559778685 3489209294878836 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 part003))

theorem initial : State 5100 mask 22000001 3478145559778685 := by
  have old := DusartWork.Range22000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 5100) (c := 4691) (by decide) (by decide) (by decide) (by decide), DusartWork.Range22000001.maskEq]
  exact old
theorem boundary : State 5100 mask 26000001 3489209294878836 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 26000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 22000001
  · exact DusartWork.Range22000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range26000001
