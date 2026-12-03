import S9High.Frozen32Part00
import S9High.Frozen32Part01
import S9High.Frozen32Part02
import S9High.Frozen32Part03
import S9High.Frozen32Part04
import S9High.Frozen32Part05
import S9High.Frozen32Part06
import S9High.Frozen32Part07
import S9High.Frozen32Part08
namespace S9FrozenTable.Row32
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 152 ((packedRow 31).codes.length-152) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 152 ≤ j) (hi : j < (packedRow 31).codes.length) : H25.PaidIndex 31 j :=
  suffix 31 152 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 152, H25.PaidIndex 31 j) : Extension.RowGoal 31 := by
  apply complete 31 (by decide) pe
  intro j hj
  by_cases early : j < 152
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row32
