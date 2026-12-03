import Mertens.Range2300001Part000
import Mertens.Range2300001Part001
import Mertens.Range2300001Part002
import Mertens.Range2300001Part003
import Mertens.Range2300001Part004
namespace DusartWork.Range2300001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 1517 mask 2278383 2300001 3316055052661415 3316766681080669 :=
  (Grid.join (Grid.join part000 part001) (Grid.join part002 (Grid.join part003 part004)))

theorem initial : State 1517 mask 2278383 3316055052661415 :=
  Grid.start (by decide) maskEq (by decide)
theorem boundary : State 1517 mask 2300001 3316766681080669 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 2300001) : LegendreInputs.reciprocalBound (1/5) x := by
  exact span.cover initial x hx hu
#print axioms verified
end DusartWork.Range2300001
