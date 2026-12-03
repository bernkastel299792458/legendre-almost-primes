import Mertens.Range58000001Part000
import Mertens.Range58000001Part001
import Mertens.Range54000001
namespace DusartWork.Range58000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 7616 mask 54000001 58000001 3536401509079645 3540909774634332 :=
  (Grid.join part000 part001)

theorem initial : State 7616 mask 54000001 3536401509079645 := by
  have old := DusartWork.Range54000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 7616) (c := 7349) (by decide) (by decide) (by decide) (by decide), DusartWork.Range54000001.maskEq]
  exact old
theorem boundary : State 7616 mask 58000001 3540909774634332 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 58000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 54000001
  · exact DusartWork.Range54000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range58000001
