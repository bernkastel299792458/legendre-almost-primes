import R27Slots00
import R27Slots01
import R27Slots02
import R27Slots03
import R27Slots04
import R27Slots05
import R27Slots06
import R27Slots07
namespace ClearedRow27
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25 Row27Sharper
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def table : List Entry := tableR27Slots00 ++ tableR27Slots01 ++ tableR27Slots02 ++ tableR27Slots03 ++ tableR27Slots04 ++ tableR27Slots05 ++ tableR27Slots06 ++ tableR27Slots07
theorem complete : table.map Entry.j = List.range (packedRow 26).codes.length := by decide +kernel
theorem paid (j : ℕ) (h : j < (packedRow 26).codes.length) : Repriced.WindowPrice 26 heights j := by
  have mem : j ∈ table.map Entry.j := by rw [complete]; exact List.mem_range.mpr h
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact eq ▸ e.fee
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 26 := goodOfPrices pe paid
#print axioms complete
#print axioms good
end ClearedRow27
