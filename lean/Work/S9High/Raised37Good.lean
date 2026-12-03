import S9High.Raised37Part00
import S9High.Raised37Part01
import S9High.Raised37Part02
import S9High.Raised37Part03
import S9High.Raised37Part04
import S9High.Raised37Part05
import S9High.Raised37Part06
import S9High.Raised37Part07
import S9High.Raised37Part08
import S9High.Raised37Part09
import S9High.Raised37Part10
import S9High.Raised37Part11
import S9High.Raised37Part12
import S9High.Raised37Part13
import S9High.Raised37Part14
import S9High.Raised37Part15
import S9High.Raised37Part16
import S9High.Raised37Part17
import S9High.Frozen37Suffix
namespace S9Reprice.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 36 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe) ++ (part14 pe) ++ (part15 pe) ++ (part16 pe) ++ (part17 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 213 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 36 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 213
  · exact prefix_paid (paidPrefix pe) 213 (covers pe) j prefixBound
  · exact lift 36 floors j hj (S9FrozenTable.Row37.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row37
