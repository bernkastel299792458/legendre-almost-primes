import Mertens.Range54000001Part000
import Mertens.Range54000001Part001
import Mertens.Range50000001
namespace DusartWork.Range54000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 7349 mask 50000001 54000001 3531525788123264 3536401509079645 :=
  (Grid.join part000 part001)

theorem initial : State 7349 mask 50000001 3531525788123264 := by
  have old := DusartWork.Range50000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 7349) (c := 7072) (by decide) (by decide) (by decide) (by decide), DusartWork.Range50000001.maskEq]
  exact old
theorem boundary : State 7349 mask 54000001 3536401509079645 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 54000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 50000001
  · exact DusartWork.Range50000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range54000001
