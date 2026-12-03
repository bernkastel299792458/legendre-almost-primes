import S9High.Raised33Part00
import S9High.Raised33Part01
import S9High.Raised33Part02
import S9High.Raised33Part03
import S9High.Raised33Part04
import S9High.Raised33Part05
import S9High.Raised33Part06
import S9High.Raised33Part07
import S9High.Raised33Part08
import S9High.Raised33Part09
import S9High.Raised33Part10
import S9High.Raised33Part11
import S9High.Raised33Part12
import S9High.Raised33Part13
import S9High.Frozen33Suffix
namespace S9Reprice.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 32 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 163 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 32 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 163
  · exact prefix_paid (paidPrefix pe) 163 (covers pe) j prefixBound
  · exact lift 32 floors j hj (S9FrozenTable.Row33.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row33
