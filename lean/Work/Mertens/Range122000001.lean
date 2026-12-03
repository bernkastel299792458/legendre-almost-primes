import Mertens.Range122000001Part000
import Mertens.Range118000001
namespace DusartWork.Range122000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 11046 mask 118000001 122000001 3584776690039926 3586792407148795 :=
  part000

theorem initial : State 11046 mask 118000001 3584776690039926 := by
  have old := DusartWork.Range118000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 11046) (c := 10863) (by decide) (by decide) (by decide) (by decide), DusartWork.Range118000001.maskEq]
  exact old
theorem boundary : State 11046 mask 122000001 3586792407148795 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 122000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 118000001
  · exact DusartWork.Range118000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range122000001
