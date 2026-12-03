import Mertens.Range78000001Part000
import Mertens.Range78000001Part001
import Mertens.Range74000001
namespace DusartWork.Range78000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 8832 mask 74000001 78000001 3556152814374833 3559417079936470 :=
  (Grid.join part000 part001)

theorem initial : State 8832 mask 74000001 3556152814374833 := by
  have old := DusartWork.Range74000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 8832) (c := 8603) (by decide) (by decide) (by decide) (by decide), DusartWork.Range74000001.maskEq]
  exact old
theorem boundary : State 8832 mask 78000001 3559417079936470 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 78000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 74000001
  · exact DusartWork.Range74000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range78000001
