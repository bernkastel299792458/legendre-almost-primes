import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row16Part00
import LegendreP2.Proofs.H23.LowScan

/-! S9 §4. Both columns of row 16. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 15)) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2] : Array (Fin 3))[j.val]!

private def receipt (a : Fin 3) : CellReceipt :=
  (#[r16s00, r16s01, r16s02])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 15),
    (receipt (which j)).slab.CoversCell 15 j := by decide +kernel

private theorem dispatched (a : Fin 3) (j : Fin (cellCount 15))
    (h : (receipt a).slab.CoversCell 15 j) :
    RootCellBound 15 j ∧ MarkedCellBound 15 j := by
  fin_cases a
  · exact cell_bounds _ j r16s00 _ _ (prefix_sound valid193) r16s00_check h
  · exact cell_bounds _ j r16s01 _ _ (prefix_sound valid236) r16s01_check h
  · exact cell_bounds _ j r16s02 _ _ (prefix_sound valid243) r16s02_check h

theorem row16_cells (j : Fin (cellCount 15)) :
    RootCellBound 15 j ∧ MarkedCellBound 15 j := dispatched (which j) j (covered j)
theorem row16_columns : RootColumn 15 ∧ MarkedColumn 15 :=
  columns_of_cell_bounds _ row16_cells

end LegendreP2.Proofs.H23
