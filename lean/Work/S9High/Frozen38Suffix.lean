import S9High.Frozen38Part00
import S9High.Frozen38Part01
import S9High.Frozen38Part02
import S9High.Frozen38Part03
import S9High.Frozen38Part04
import S9High.Frozen38Part05
import S9High.Frozen38Part06
import S9High.Frozen38Part07
import S9High.Frozen38Part08
namespace S9FrozenTable.Row38
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 219 ((packedRow 37).codes.length-219) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 219 ≤ j) (hi : j < (packedRow 37).codes.length) : H25.PaidIndex 37 j :=
  suffix 37 219 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 219, H25.PaidIndex 37 j) : Extension.RowGoal 37 := by
  apply complete 37 (by decide) pe
  intro j hj
  by_cases early : j < 219
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row38
