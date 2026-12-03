import R28Slots00
import R28Slots01
import R28Slots02
import R28Slots03
import R28Slots04
import R28Slots05
import R28Slots06
import R28Slots07
namespace ClearedRow28
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25 Row28Sharper
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def table : List Entry := tableR28Slots00 ++ tableR28Slots01 ++ tableR28Slots02 ++ tableR28Slots03 ++ tableR28Slots04 ++ tableR28Slots05 ++ tableR28Slots06 ++ tableR28Slots07
theorem complete : table.map Entry.j = List.range (packedRow 27).codes.length := by decide +kernel
theorem paid (j : ℕ) (h : j < (packedRow 27).codes.length) : Repriced.WindowPrice 27 heights j := by
  have mem : j ∈ table.map Entry.j := by rw [complete]; exact List.mem_range.mpr h
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact eq ▸ e.fee
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 27 := goodOfPrices pe paid
#print axioms complete
#print axioms good
end ClearedRow28
