import Mertens.Range106000001Part000
import Mertens.Range102000001
namespace DusartWork.Range106000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 10296 mask 102000001 106000001 3575914121594499 3578261395622407 :=
  part000

theorem initial : State 10296 mask 102000001 3575914121594499 := by
  have old := DusartWork.Range102000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 10296) (c := 10100) (by decide) (by decide) (by decide) (by decide), DusartWork.Range102000001.maskEq]
  exact old
theorem boundary : State 10296 mask 106000001 3578261395622407 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 106000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 102000001
  · exact DusartWork.Range102000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range106000001
