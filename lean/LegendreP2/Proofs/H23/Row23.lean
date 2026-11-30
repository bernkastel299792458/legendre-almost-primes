import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row23Part00
import LegendreP2.Proofs.H23.Scan01

/-! S9 §4. Both columns of row 23. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 22)) : Fin 8 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7] : Array (Fin 8))[j.val]!

private def receipt (a : Fin 8) : CellReceipt :=
  (#[r23s00, r23s01, r23s02, r23s03, r23s04, r23s05, r23s06, r23s07])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 22),
    (receipt (which j)).slab.CoversCell 22 j := by decide +kernel

private theorem dispatched (a : Fin 8) (j : Fin (cellCount 22))
    (h : (receipt a).slab.CoversCell 22 j) :
    RootCellBound 22 j ∧ MarkedCellBound 22 j := by
  fin_cases a
  · exact cell_bounds _ j r23s00 _ _ (prefix_sound valid1720) r23s00_check h
  · exact cell_bounds _ j r23s01 _ _ (prefix_sound valid1826) r23s01_check h
  · exact cell_bounds _ j r23s02 _ _ (prefix_sound valid1974) r23s02_check h
  · exact cell_bounds _ j r23s03 _ _ (prefix_sound valid2111) r23s03_check h
  · exact cell_bounds _ j r23s04 _ _ (prefix_sound valid2249) r23s04_check h
  · exact cell_bounds _ j r23s05 _ _ (prefix_sound valid2396) r23s05_check h
  · exact cell_bounds _ j r23s06 _ _ (prefix_sound valid2552) r23s06_check h
  · exact cell_bounds _ j r23s07 _ _ (prefix_sound valid2600) r23s07_check h

theorem row23_cells (j : Fin (cellCount 22)) :
    RootCellBound 22 j ∧ MarkedCellBound 22 j := dispatched (which j) j (covered j)
theorem row23_columns : RootColumn 22 ∧ MarkedColumn 22 :=
  columns_of_cell_bounds _ row23_cells

end LegendreP2.Proofs.H23
