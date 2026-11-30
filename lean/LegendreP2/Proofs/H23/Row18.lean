import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row18Part00
import LegendreP2.Proofs.H23.LowScan

/-! S9 §4. Both columns of row 18. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 17)) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : Array (Fin 3))[j.val]!

private def receipt (a : Fin 3) : CellReceipt :=
  (#[r18s00, r18s01, r18s02])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 17),
    (receipt (which j)).slab.CoversCell 17 j := by decide +kernel

private theorem dispatched (a : Fin 3) (j : Fin (cellCount 17))
    (h : (receipt a).slab.CoversCell 17 j) :
    RootCellBound 17 j ∧ MarkedCellBound 17 j := by
  fin_cases a
  · exact cell_bounds _ j r18s00 _ _ (prefix_sound valid348) r18s00_check h
  · exact cell_bounds _ j r18s01 _ _ (prefix_sound valid409) r18s01_check h
  · exact cell_bounds _ j r18s02 _ _ (prefix_sound valid446) r18s02_check h

theorem row18_cells (j : Fin (cellCount 17)) :
    RootCellBound 17 j ∧ MarkedCellBound 17 j := dispatched (which j) j (covered j)
theorem row18_columns : RootColumn 17 ∧ MarkedColumn 17 :=
  columns_of_cell_bounds _ row18_cells

end LegendreP2.Proofs.H23
