import R26Slots00
import R26Slots01
import R26Slots02
import R26Slots03
import R26Slots04
import R26Slots05
import R26Slots06
import R26Slots07
namespace ClearedRow26
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25 Row26Sharper
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def table : List Entry := tableR26Slots00 ++ tableR26Slots01 ++ tableR26Slots02 ++ tableR26Slots03 ++ tableR26Slots04 ++ tableR26Slots05 ++ tableR26Slots06 ++ tableR26Slots07
theorem complete : table.map Entry.j = List.range (packedRow 25).codes.length := by decide +kernel
theorem paid (j : ℕ) (h : j < (packedRow 25).codes.length) : Repriced.WindowPrice 25 heights j := by
  have mem : j ∈ table.map Entry.j := by rw [complete]; exact List.mem_range.mpr h
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact eq ▸ e.fee
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 25 := goodOfPrices pe paid
#print axioms complete
#print axioms good
end ClearedRow26
