import Mertens.Range82000001Part000
import Mertens.Range82000001Part001
import Mertens.Range78000001
namespace DusartWork.Range82000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 9056 mask 78000001 82000001 3559417079936470 3562512316162146 :=
  (Grid.join part000 part001)

theorem initial : State 9056 mask 78000001 3559417079936470 := by
  have old := DusartWork.Range78000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 9056) (c := 8832) (by decide) (by decide) (by decide) (by decide), DusartWork.Range78000001.maskEq]
  exact old
theorem boundary : State 9056 mask 82000001 3562512316162146 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 82000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 78000001
  · exact DusartWork.Range78000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range82000001
