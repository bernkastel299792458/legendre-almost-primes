import S9High.Frozen31Part00
import S9High.Frozen31Part01
import S9High.Frozen31Part02
import S9High.Frozen31Part03
import S9High.Frozen31Part04
import S9High.Frozen31Part05
import S9High.Frozen31Part06
namespace S9FrozenTable.Row31
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6
theorem table_covers : allSuffix.map Entry.j = List.range' 166 ((packedRow 30).codes.length-166) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 166 ≤ j) (hi : j < (packedRow 30).codes.length) : H25.PaidIndex 30 j :=
  suffix 30 166 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 166, H25.PaidIndex 30 j) : Extension.RowGoal 30 := by
  apply complete 30 (by decide) pe
  intro j hj
  by_cases early : j < 166
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row31
