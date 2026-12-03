import Mertens.Range90000001Part000
import Mertens.Range86000001
namespace DusartWork.Range90000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 9487 mask 86000001 90000001 3565448813535841 3568244718683722 :=
  part000

theorem initial : State 9487 mask 86000001 3565448813535841 := by
  have old := DusartWork.Range86000001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 9487) (c := 9274) (by decide) (by decide) (by decide) (by decide), DusartWork.Range86000001.maskEq]
  exact old
theorem boundary : State 9487 mask 90000001 3568244718683722 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 90000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 86000001
  · exact DusartWork.Range86000001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range90000001
