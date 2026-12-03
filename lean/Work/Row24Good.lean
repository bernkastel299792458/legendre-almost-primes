import Slots00
import Slots01
import Slots02
import Slots03
import Slots04
import Slots05
import Slots06
import Slots07
namespace ClearedRow24
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
def table : List Entry := tableSlots00 ++ tableSlots01 ++ tableSlots02 ++ tableSlots03 ++ tableSlots04 ++ tableSlots05 ++ tableSlots06 ++ tableSlots07
theorem complete : table.map Entry.j = List.range (packedRow 23).codes.length := by decide +kernel
theorem paid (j : ℕ) (h : j < (packedRow 23).codes.length) : Repriced.WindowPrice 23 heights j := by
  have mem : j ∈ table.map Entry.j := by rw [complete]; exact List.mem_range.mpr h
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact eq ▸ e.fee
theorem good (pe : LegendreInputs.PrimeEstimates) : Extension.RowGoal 23 :=
  Repriced.withGrant pe 23 (by decide) heights debit budget paid
#print axioms complete
#print axioms good
end ClearedRow24
