import S9High.Raised36Part00
import S9High.Raised36Part01
import S9High.Raised36Part02
import S9High.Raised36Part03
import S9High.Raised36Part04
import S9High.Raised36Part05
import S9High.Raised36Part06
import S9High.Raised36Part07
import S9High.Raised36Part08
import S9High.Raised36Part09
import S9High.Raised36Part10
import S9High.Raised36Part11
import S9High.Raised36Part12
import S9High.Raised36Part13
import S9High.Raised36Part14
import S9High.Raised36Part15
import S9High.Raised36Part16
import S9High.Frozen36Suffix
namespace S9Reprice.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 35 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe) ++ (part14 pe) ++ (part15 pe) ++ (part16 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 199 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 35 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 199
  · exact prefix_paid (paidPrefix pe) 199 (covers pe) j prefixBound
  · exact lift 35 floors j hj (S9FrozenTable.Row36.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row36
