import S9High.Frozen37Part00
import S9High.Frozen37Part01
import S9High.Frozen37Part02
import S9High.Frozen37Part03
import S9High.Frozen37Part04
import S9High.Frozen37Part05
import S9High.Frozen37Part06
import S9High.Frozen37Part07
import S9High.Frozen37Part08
namespace S9FrozenTable.Row37
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 213 ((packedRow 36).codes.length-213) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 213 ≤ j) (hi : j < (packedRow 36).codes.length) : H25.PaidIndex 36 j :=
  suffix 36 213 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 213, H25.PaidIndex 36 j) : Extension.RowGoal 36 := by
  apply complete 36 (by decide) pe
  intro j hj
  by_cases early : j < 213
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row37
