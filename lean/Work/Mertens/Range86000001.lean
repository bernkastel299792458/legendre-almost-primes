import Mertens.Range86000001Part000
import Mertens.Range86000001Part001
import Mertens.Range82000001
namespace DusartWork.Range86000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 9274 mask 82000001 86000001 3562512316162146 3565448813535841 :=
  (Grid.join part000 part001)

theorem initial : State 9274 mask 82000001 3562512316162146 := by
  have old := DusartWork.Range82000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 9274) (c := 9056) (by decide) (by decide) (by decide) (by decide), DusartWork.Range82000001.maskEq]
  exact old
theorem boundary : State 9274 mask 86000001 3565448813535841 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 86000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 82000001
  · exact DusartWork.Range82000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range86000001
