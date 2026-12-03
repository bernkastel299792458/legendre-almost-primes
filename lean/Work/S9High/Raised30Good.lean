import S9High.Raised30Part00
import S9High.Raised30Part01
import S9High.Raised30Part02
import S9High.Raised30Part03
import S9High.Raised30Part04
import S9High.Raised30Part05
import S9High.Raised30Part06
import S9High.Raised30Part07
import S9High.Raised30Part08
import S9High.Raised30Part09
import S9High.Raised30Part10
import S9High.Raised30Part11
import S9High.Raised30Part12
import S9High.Raised30Part13
import S9High.Frozen30Suffix
namespace S9Reprice.Row30
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 29 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 166 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 29 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 166
  · exact prefix_paid (paidPrefix pe) 166 (covers pe) j prefixBound
  · exact lift 29 floors j hj (S9FrozenTable.Row30.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row30
