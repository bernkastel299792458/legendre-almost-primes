import R25Slots00
import R25Slots01
import R25Slots02
import R25Slots03
import R25Slots04
import R25Slots05
import R25Slots06
import R25Slots07
namespace ClearedRow25
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25 Row25Sharper
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def table : List Entry := tableR25Slots00 ++ tableR25Slots01 ++ tableR25Slots02 ++ tableR25Slots03 ++ tableR25Slots04 ++ tableR25Slots05 ++ tableR25Slots06 ++ tableR25Slots07
theorem complete : table.map Entry.j = List.range (packedRow 24).codes.length := by decide +kernel
theorem paid (j : ℕ) (h : j < (packedRow 24).codes.length) : Repriced.WindowPrice 24 heights j := by
  have mem : j ∈ table.map Entry.j := by rw [complete]; exact List.mem_range.mpr h
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact eq ▸ e.fee
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 24 := goodOfPrices pe paid
#print axioms complete
#print axioms good
end ClearedRow25
