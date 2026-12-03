import Mertens.Range110000001Part000
import Mertens.Range106000001
namespace DusartWork.Range110000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 10489 mask 106000001 110000001 3578261395622407 3580519099405800 :=
  part000

theorem initial : State 10489 mask 106000001 3578261395622407 := by
  have old := DusartWork.Range106000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 10489) (c := 10296) (by decide) (by decide) (by decide) (by decide), DusartWork.Range106000001.maskEq]
  exact old
theorem boundary : State 10489 mask 110000001 3580519099405800 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 110000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 106000001
  · exact DusartWork.Range106000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range110000001
