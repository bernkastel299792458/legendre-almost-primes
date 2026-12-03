import Mertens.Range98000001Part000
import Mertens.Range94000001
namespace DusartWork.Range98000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 9900 mask 94000001 98000001 3570914944881187 3573470805326284 :=
  part000

theorem initial : State 9900 mask 94000001 3570914944881187 := by
  have old := DusartWork.Range94000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 9900) (c := 9696) (by decide) (by decide) (by decide) (by decide), DusartWork.Range94000001.maskEq]
  exact old
theorem boundary : State 9900 mask 98000001 3573470805326284 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 98000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 94000001
  · exact DusartWork.Range94000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range98000001
