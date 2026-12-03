import Mertens.Range46000001Part000
import Mertens.Range46000001Part001
import Mertens.Range42000001
namespace DusartWork.Range46000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 6783 mask 42000001 46000001 3520395857252606 3526219668750461 :=
  (Grid.join part000 part001)

theorem initial : State 6783 mask 42000001 3520395857252606 := by
  have old := DusartWork.Range42000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 6783) (c := 6481) (by decide) (by decide) (by decide) (by decide), DusartWork.Range42000001.maskEq]
  exact old
theorem boundary : State 6783 mask 46000001 3526219668750461 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 46000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 42000001
  · exact DusartWork.Range42000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range46000001
