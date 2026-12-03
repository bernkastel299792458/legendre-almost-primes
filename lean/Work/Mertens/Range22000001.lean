import Mertens.Range22000001Part000
import Mertens.Range22000001Part001
import Mertens.Range22000001Part002
import Mertens.Range22000001Part003
import Mertens.Range22000001Part004
import Mertens.Range18000001
namespace DusartWork.Range22000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 4691 mask 18000001 22000001 3464706661030105 3478145559778685 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 (Grid.join part003 part004)))

theorem initial : State 4691 mask 18000001 3464706661030105 := by
  have old := DusartWork.Range18000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 4691) (c := 4243) (by decide) (by decide) (by decide) (by decide), DusartWork.Range18000001.maskEq]
  exact old
theorem boundary : State 4691 mask 22000001 3478145559778685 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 22000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 18000001
  · exact DusartWork.Range18000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range22000001
