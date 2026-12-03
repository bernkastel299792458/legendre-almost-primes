import S9High.Raised35Part00
import S9High.Raised35Part01
import S9High.Raised35Part02
import S9High.Raised35Part03
import S9High.Raised35Part04
import S9High.Raised35Part05
import S9High.Raised35Part06
import S9High.Raised35Part07
import S9High.Raised35Part08
import S9High.Raised35Part09
import S9High.Raised35Part10
import S9High.Raised35Part11
import S9High.Raised35Part12
import S9High.Raised35Part13
import S9High.Raised35Part14
import S9High.Raised35Part15
import S9High.Frozen35Suffix
namespace S9Reprice.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 34 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe) ++ (part14 pe) ++ (part15 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 185 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 34 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 185
  · exact prefix_paid (paidPrefix pe) 185 (covers pe) j prefixBound
  · exact lift 34 floors j hj (S9FrozenTable.Row35.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row35
