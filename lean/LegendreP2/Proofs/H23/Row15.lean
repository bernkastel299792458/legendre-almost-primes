import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row15Part00
import LegendreP2.Proofs.H23.LowScan

/-! S9 §4. Both columns of row 15. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 14)) : Fin 2 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Array (Fin 2))[j.val]!

private def receipt (a : Fin 2) : CellReceipt :=
  (#[r15s00, r15s01])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 14),
    (receipt (which j)).slab.CoversCell 14 j := by decide +kernel

private theorem dispatched (a : Fin 2) (j : Fin (cellCount 14))
    (h : (receipt a).slab.CoversCell 14 j) :
    RootCellBound 14 j ∧ MarkedCellBound 14 j := by
  fin_cases a
  · exact cell_bounds _ j r15s00 _ _ (prefix_sound valid141) r15s00_check h
  · exact cell_bounds _ j r15s01 _ _ (prefix_sound valid161) r15s01_check h

theorem row15_cells (j : Fin (cellCount 14)) :
    RootCellBound 14 j ∧ MarkedCellBound 14 j := dispatched (which j) j (covered j)
theorem row15_columns : RootColumn 14 ∧ MarkedColumn 14 :=
  columns_of_cell_bounds _ row15_cells

end LegendreP2.Proofs.H23
