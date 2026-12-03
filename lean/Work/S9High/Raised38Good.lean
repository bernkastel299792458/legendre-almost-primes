import S9High.Raised38Part00
import S9High.Raised38Part01
import S9High.Raised38Part02
import S9High.Raised38Part03
import S9High.Raised38Part04
import S9High.Raised38Part05
import S9High.Raised38Part06
import S9High.Raised38Part07
import S9High.Raised38Part08
import S9High.Raised38Part09
import S9High.Raised38Part10
import S9High.Raised38Part11
import S9High.Raised38Part12
import S9High.Raised38Part13
import S9High.Raised38Part14
import S9High.Raised38Part15
import S9High.Raised38Part16
import S9High.Raised38Part17
import S9High.Raised38Part18
import S9High.Frozen38Suffix
namespace S9Reprice.Row38
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 220000
set_option Elab.async false
def paidPrefix (pe : LegendreInputs.PrimeEstimates) : List (Entry 37 prices pe) := (part0 pe) ++ (part1 pe) ++ (part2 pe) ++ (part3 pe) ++ (part4 pe) ++ (part5 pe) ++ (part6 pe) ++ (part7 pe) ++ (part8 pe) ++ (part9 pe) ++ (part10 pe) ++ (part11 pe) ++ (part12 pe) ++ (part13 pe) ++ (part14 pe) ++ (part15 pe) ++ (part16 pe) ++ (part17 pe) ++ (part18 pe)
theorem covers (pe : LegendreInputs.PrimeEstimates) : (paidPrefix pe).map Entry.j = List.range 219 := by rfl
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 37 := by
  apply goodOfPrices pe
  intro j hj
  by_cases prefixBound : j < 219
  · exact prefix_paid (paidPrefix pe) 219 (covers pe) j prefixBound
  · exact lift 37 floors j hj (S9FrozenTable.Row38.suffix_paid j (by omega) hj)
#print axioms good
end S9Reprice.Row38
