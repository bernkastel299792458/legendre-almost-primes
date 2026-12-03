import Mertens.Range114000001Part000
import Mertens.Range110000001
namespace DusartWork.Range114000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 10678 mask 110000001 114000001 3580519099405800 3582686137004743 :=
  part000

theorem initial : State 10678 mask 110000001 3580519099405800 := by
  have old := DusartWork.Range110000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 10678) (c := 10489) (by decide) (by decide) (by decide) (by decide), DusartWork.Range110000001.maskEq]
  exact old
theorem boundary : State 10678 mask 114000001 3582686137004743 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 114000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 110000001
  · exact DusartWork.Range110000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range114000001
