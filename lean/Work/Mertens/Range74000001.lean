import Mertens.Range74000001Part000
import Mertens.Range74000001Part001
import Mertens.Range70000001
namespace DusartWork.Range74000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 8603 mask 70000001 74000001 3552693020090221 3556152814374833 :=
  (Grid.join part000 part001)

theorem initial : State 8603 mask 70000001 3552693020090221 := by
  have old := DusartWork.Range70000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 8603) (c := 8367) (by decide) (by decide) (by decide) (by decide), DusartWork.Range70000001.maskEq]
  exact old
theorem boundary : State 8603 mask 74000001 3556152814374833 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 74000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 70000001
  · exact DusartWork.Range70000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range74000001
