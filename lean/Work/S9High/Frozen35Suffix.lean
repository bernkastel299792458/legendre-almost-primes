import S9High.Frozen35Part00
import S9High.Frozen35Part01
import S9High.Frozen35Part02
import S9High.Frozen35Part03
import S9High.Frozen35Part04
import S9High.Frozen35Part05
import S9High.Frozen35Part06
import S9High.Frozen35Part07
import S9High.Frozen35Part08
namespace S9FrozenTable.Row35
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 185 ((packedRow 34).codes.length-185) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 185 ≤ j) (hi : j < (packedRow 34).codes.length) : H25.PaidIndex 34 j :=
  suffix 34 185 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 185, H25.PaidIndex 34 j) : Extension.RowGoal 34 := by
  apply complete 34 (by decide) pe
  intro j hj
  by_cases early : j < 185
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row35
