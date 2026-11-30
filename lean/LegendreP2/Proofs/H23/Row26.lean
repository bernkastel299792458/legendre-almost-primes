import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row26Part00
import LegendreP2.Proofs.H23.Scan02
import LegendreP2.Proofs.H23.Scan03

/-! S9 §4. Both columns of row 26. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 25)) : Fin 14 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13] : Array (Fin 14))[j.val]!

private def receipt (a : Fin 14) : CellReceipt :=
  (#[r26s00, r26s01, r26s02, r26s03, r26s04, r26s05, r26s06, r26s07, r26s08, r26s09, r26s10, r26s11, r26s12, r26s13])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 25),
    (receipt (which j)).slab.CoversCell 25 j := by decide +kernel

private theorem dispatched (a : Fin 14) (j : Fin (cellCount 25))
    (h : (receipt a).slab.CoversCell 25 j) :
    RootCellBound 25 j ∧ MarkedCellBound 25 j := by
  fin_cases a
  · exact cell_bounds _ j r26s00 _ _ (prefix_sound valid4781) r26s00_check h
  · exact cell_bounds _ j r26s01 _ _ (prefix_sound valid4954) r26s01_check h
  · exact cell_bounds _ j r26s02 _ _ (prefix_sound valid5115) r26s02_check h
  · exact cell_bounds _ j r26s03 _ _ (prefix_sound valid5301) r26s03_check h
  · exact cell_bounds _ j r26s04 _ _ (prefix_sound valid5473) r26s04_check h
  · exact cell_bounds _ j r26s05 _ _ (prefix_sound valid5672) r26s05_check h
  · exact cell_bounds _ j r26s06 _ _ (prefix_sound valid5856) r26s06_check h
  · exact cell_bounds _ j r26s07 _ _ (prefix_sound valid6069) r26s07_check h
  · exact cell_bounds _ j r26s08 _ _ (prefix_sound valid6266) r26s08_check h
  · exact cell_bounds _ j r26s09 _ _ (prefix_sound valid6447) r26s09_check h
  · exact cell_bounds _ j r26s10 _ _ (prefix_sound valid6681) r26s10_check h
  · exact cell_bounds _ j r26s11 _ _ (prefix_sound valid6923) r26s11_check h
  · exact cell_bounds _ j r26s12 _ _ (prefix_sound valid7174) r26s12_check h
  · exact cell_bounds _ j r26s13 _ _ (prefix_sound valid7251) r26s13_check h

theorem row26_cells (j : Fin (cellCount 25)) :
    RootCellBound 25 j ∧ MarkedCellBound 25 j := dispatched (which j) j (covered j)
theorem row26_columns : RootColumn 25 ∧ MarkedColumn 25 :=
  columns_of_cell_bounds _ row26_cells

end LegendreP2.Proofs.H23
