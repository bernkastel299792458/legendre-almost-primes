import Mertens.Range50000001Part000
import Mertens.Range50000001Part001
import Mertens.Range46000001
namespace DusartWork.Range50000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 7072 mask 46000001 50000001 3526219668750461 3531525788123264 :=
  (Grid.join part000 part001)

theorem initial : State 7072 mask 46000001 3526219668750461 := by
  have old := DusartWork.Range46000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 7072) (c := 6783) (by decide) (by decide) (by decide) (by decide), DusartWork.Range46000001.maskEq]
  exact old
theorem boundary : State 7072 mask 50000001 3531525788123264 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 50000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 46000001
  · exact DusartWork.Range46000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range50000001
