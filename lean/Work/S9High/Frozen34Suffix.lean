import S9High.Frozen34Part00
import S9High.Frozen34Part01
import S9High.Frozen34Part02
import S9High.Frozen34Part03
import S9High.Frozen34Part04
import S9High.Frozen34Part05
import S9High.Frozen34Part06
import S9High.Frozen34Part07
import S9High.Frozen34Part08
namespace S9FrozenTable.Row34
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 179 ((packedRow 33).codes.length-179) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 179 ≤ j) (hi : j < (packedRow 33).codes.length) : H25.PaidIndex 33 j :=
  suffix 33 179 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 179, H25.PaidIndex 33 j) : Extension.RowGoal 33 := by
  apply complete 33 (by decide) pe
  intro j hj
  by_cases early : j < 179
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row34
