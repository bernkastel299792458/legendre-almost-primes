import Mertens.Range70000001Part000
import Mertens.Range70000001Part001
import Mertens.Range66000001
namespace DusartWork.Range70000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 8367 mask 66000001 70000001 3549017069201593 3552693020090221 :=
  (Grid.join part000 part001)

theorem initial : State 8367 mask 66000001 3549017069201593 := by
  have old := DusartWork.Range66000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 8367) (c := 8125) (by decide) (by decide) (by decide) (by decide), DusartWork.Range66000001.maskEq]
  exact old
theorem boundary : State 8367 mask 70000001 3552693020090221 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 70000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 66000001
  · exact DusartWork.Range66000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range70000001
