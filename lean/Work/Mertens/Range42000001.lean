import Mertens.Range42000001Part000
import Mertens.Range42000001Part001
import Mertens.Range42000001Part002
import Mertens.Range38000001
namespace DusartWork.Range42000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 6481 mask 38000001 42000001 3513953688771097 3520395857252606 :=
  (Grid.join part000 (Grid.join part001 part002))

theorem initial : State 6481 mask 38000001 3513953688771097 := by
  have old := DusartWork.Range38000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 6481) (c := 6165) (by decide) (by decide) (by decide) (by decide), DusartWork.Range38000001.maskEq]
  exact old
theorem boundary : State 6481 mask 42000001 3520395857252606 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 42000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 38000001
  · exact DusartWork.Range38000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range42000001
