import Mertens.Range3000001Part000
import Mertens.Range3000001Part001
import Mertens.Range3000001Part002
import Mertens.Range3000001Part003
import Mertens.Range3000001Part004
import Mertens.Range3000001Part005
import Mertens.Range3000001Part006
import Mertens.Range3000001Part007
import Mertens.Range3000001Part008
import Mertens.Range3000001Part009
import Mertens.Range3000001Part010
import Mertens.Range3000001Part011
import Mertens.Range3000001Part012
import Mertens.Range3000001Part013
import Mertens.Range3000001Part014
import Mertens.Range3000001Part015
import Mertens.Range3000001Part016
import Mertens.Range3000001Part017
import Mertens.Range3000001Part018
import Mertens.Range3000001Part019
import Mertens.Range3000001Part020
import Mertens.Range3000001Part021
import Mertens.Range3000001Part022
import Mertens.Range3000001Part023
import Mertens.Range3000001Part024
import Mertens.Range3000001Part025
import Mertens.Range3000001Part026
import Mertens.Range3000001Part027
import Mertens.Range3000001Part028
import Mertens.Range3000001Part029
import Mertens.Range3000001Part030
import Mertens.Range3000001Part031
import Mertens.Range3000001Part032
import Mertens.Range3000001Part033
import Mertens.Range2500001
namespace DusartWork.Range3000001
open LegendreP2.Primes DusartWork.Grid
theorem span : Span 1733 mask 2500001 3000001 3323131984436817 3336989027051409 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join part000 part001) (Grid.join part002 part003)) (Grid.join (Grid.join part004 part005) (Grid.join part006 part007))) (Grid.join (Grid.join (Grid.join part008 part009) (Grid.join part010 part011)) (Grid.join (Grid.join part012 part013) (Grid.join part014 (Grid.join part015 part016))))) (Grid.join (Grid.join (Grid.join (Grid.join part017 part018) (Grid.join part019 part020)) (Grid.join (Grid.join part021 part022) (Grid.join part023 part024))) (Grid.join (Grid.join (Grid.join part025 part026) (Grid.join part027 part028)) (Grid.join (Grid.join part029 part030) (Grid.join part031 (Grid.join part032 part033))))))

theorem initial : State 1733 mask 2500001 3323131984436817 := by
  have old := DusartWork.Range2500001.boundary
  unfold State at old ⊢
  rw [←maskEq, Grid.sameMask (b := 1733) (c := 1582) (by decide) (by decide) (by decide) (by decide), DusartWork.Range2500001.maskEq]
  exact old
theorem boundary : State 1733 mask 3000001 3336989027051409 := span.extend initial
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < 3000001) : LegendreInputs.reciprocalBound (1/5) x := by
  by_cases earlier : x < 2500001
  · exact DusartWork.Range2500001.verified x hx earlier
  · exact span.cover initial x (le_of_not_gt earlier) hu
#print axioms verified
end DusartWork.Range3000001
