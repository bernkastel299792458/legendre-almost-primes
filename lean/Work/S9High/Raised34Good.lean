import S9High.Raised34Part00
import S9High.Raised34Part01
import S9High.Raised34Part02
import S9High.Raised34Part03
import S9High.Raised34Part04
import S9High.Raised34Part05
import S9High.Raised34Part06
import S9High.Raised34Part07
import S9High.Raised34Part08
import S9High.Raised34Part09
import S9High.Raised34Part10
import S9High.Raised34Part11
import S9High.Raised34Part12
import S9High.Raised34Part13
import S9High.Raised34Part14
import S9High.Frozen34Suffix
namespace S9Reprice.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 33 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe) ++ (part14 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 179 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 33 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 179
  · exact prefix_paid (paidPrefix pe) 179 (covers pe) j prefixBound
  · exact lift 33 floors j hj (S9FrozenTable.Row34.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row34
