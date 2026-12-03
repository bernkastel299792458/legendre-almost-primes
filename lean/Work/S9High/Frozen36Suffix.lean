import S9High.Frozen36Part00
import S9High.Frozen36Part01
import S9High.Frozen36Part02
import S9High.Frozen36Part03
import S9High.Frozen36Part04
import S9High.Frozen36Part05
import S9High.Frozen36Part06
import S9High.Frozen36Part07
import S9High.Frozen36Part08
namespace S9FrozenTable.Row36
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 199 ((packedRow 35).codes.length-199) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 199 ≤ j) (hi : j < (packedRow 35).codes.length) : H25.PaidIndex 35 j :=
  suffix 35 199 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 199, H25.PaidIndex 35 j) : Extension.RowGoal 35 := by
  apply complete 35 (by decide) pe
  intro j hj
  by_cases early : j < 199
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row36
