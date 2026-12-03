import Mertens.Range94000001Part000
import Mertens.Range90000001
namespace DusartWork.Range94000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 9696 mask 90000001 94000001 3568244718683722 3570914944881187 :=
  part000

theorem initial : State 9696 mask 90000001 3568244718683722 := by
  have old := DusartWork.Range90000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 9696) (c := 9487) (by decide) (by decide) (by decide) (by decide), DusartWork.Range90000001.maskEq]
  exact old
theorem boundary : State 9696 mask 94000001 3570914944881187 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 94000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 90000001
  · exact DusartWork.Range90000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range94000001
