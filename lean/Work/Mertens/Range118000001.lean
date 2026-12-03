import Mertens.Range118000001Part000
import Mertens.Range114000001
namespace DusartWork.Range118000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 10863 mask 114000001 118000001 3582686137004743 3584776690039926 :=
  part000

theorem initial : State 10863 mask 114000001 3582686137004743 := by
  have old := DusartWork.Range114000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 10863) (c := 10678) (by decide) (by decide) (by decide) (by decide), DusartWork.Range114000001.maskEq]
  exact old
theorem boundary : State 10863 mask 118000001 3584776690039926 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 118000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 114000001
  · exact DusartWork.Range114000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range118000001
