import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row21Part00
import LegendreP2.Proofs.H23.Scan00
import LegendreP2.Proofs.H23.Scan01

/-! S9 §4. Both columns of row 21. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 20)) : Fin 6 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : Array (Fin 6))[j.val]!

private def receipt (a : Fin 6) : CellReceipt :=
  (#[r21s00, r21s01, r21s02, r21s03, r21s04, r21s05])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 20),
    (receipt (which j)).slab.CoversCell 20 j := by decide +kernel

private theorem dispatched (a : Fin 6) (j : Fin (cellCount 20))
    (h : (receipt a).slab.CoversCell 20 j) :
    RootCellBound 20 j ∧ MarkedCellBound 20 j := by
  fin_cases a
  · exact cell_bounds _ j r21s00 _ _ (prefix_sound valid887) r21s00_check h
  · exact cell_bounds _ j r21s01 _ _ (prefix_sound valid981) r21s01_check h
  · exact cell_bounds _ j r21s02 _ _ (prefix_sound valid1060) r21s02_check h
  · exact cell_bounds _ j r21s03 _ _ (prefix_sound valid1168) r21s03_check h
  · exact cell_bounds _ j r21s04 _ _ (prefix_sound valid1282) r21s04_check h
  · exact cell_bounds _ j r21s05 _ _ (prefix_sound valid1354) r21s05_check h

theorem row21_cells (j : Fin (cellCount 20)) :
    RootCellBound 20 j ∧ MarkedCellBound 20 j := dispatched (which j) j (covered j)
theorem row21_columns : RootColumn 20 ∧ MarkedColumn 20 :=
  columns_of_cell_bounds _ row21_cells

end LegendreP2.Proofs.H23
