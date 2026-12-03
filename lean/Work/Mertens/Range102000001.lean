import Mertens.Range102000001Part000
import Mertens.Range98000001
namespace DusartWork.Range102000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 10100 mask 98000001 102000001 3573470805326284 3575914121594499 :=
  part000

theorem initial : State 10100 mask 98000001 3573470805326284 := by
  have old := DusartWork.Range98000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 10100) (c := 9900) (by decide) (by decide) (by decide) (by decide), DusartWork.Range98000001.maskEq]
  exact old
theorem boundary : State 10100 mask 102000001 3575914121594499 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 102000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 98000001
  · exact DusartWork.Range98000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range102000001
