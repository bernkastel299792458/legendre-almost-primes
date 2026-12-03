import Mertens.Range7000001Part000
import Mertens.Range7000001Part001
import Mertens.Range7000001Part002
import Mertens.Range7000001Part003
import Mertens.Range6000001
namespace DusartWork.Range7000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 2646 mask 6000001 7000001 3388119527926409 3399193013720103 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 part003))

theorem initial : State 2646 mask 6000001 3388119527926409 := by
  have old := DusartWork.Range6000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 2646) (c := 2450) (by decide) (by decide) (by decide) (by decide), DusartWork.Range6000001.maskEq]
  exact old
theorem boundary : State 2646 mask 7000001 3399193013720103 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 7000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 6000001
  · exact DusartWork.Range6000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range7000001
