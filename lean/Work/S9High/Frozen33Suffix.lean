import S9High.Frozen33Part00
import S9High.Frozen33Part01
import S9High.Frozen33Part02
import S9High.Frozen33Part03
import S9High.Frozen33Part04
import S9High.Frozen33Part05
import S9High.Frozen33Part06
import S9High.Frozen33Part07
import S9High.Frozen33Part08
namespace S9FrozenTable.Row33
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option Elab.async false
def allSuffix := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8
theorem table_covers : allSuffix.map Entry.j = List.range' 163 ((packedRow 32).codes.length-163) := by decide +kernel
theorem suffix_paid (j : ℕ) (lo : 163 ≤ j) (hi : j < (packedRow 32).codes.length) : H25.PaidIndex 32 j :=
  suffix 32 163 allSuffix table_covers j lo hi
theorem from_prefix (pe : LegendreInputs.PrimeEstimates) (paid : ∀ j < 163, H25.PaidIndex 32 j) : Extension.RowGoal 32 := by
  apply complete 32 (by decide) pe
  intro j hj
  by_cases early : j < 163
  · exact paid j early
  · exact suffix_paid j (by omega) hj
#print axioms from_prefix
end S9FrozenTable.Row33
