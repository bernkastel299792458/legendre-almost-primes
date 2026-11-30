import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row22Part00
import LegendreP2.Proofs.H23.Scan01

/-! S9 §4. Both columns of row 22. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 21)) : Fin 6 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : Array (Fin 6))[j.val]!

private def receipt (a : Fin 6) : CellReceipt :=
  (#[r22s00, r22s01, r22s02, r22s03, r22s04, r22s05])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 21),
    (receipt (which j)).slab.CoversCell 21 j := by decide +kernel

private theorem dispatched (a : Fin 6) (j : Fin (cellCount 21))
    (h : (receipt a).slab.CoversCell 21 j) :
    RootCellBound 21 j ∧ MarkedCellBound 21 j := by
  fin_cases a
  · exact cell_bounds _ j r22s00 _ _ (prefix_sound valid1481) r22s00_check h
  · exact cell_bounds _ j r22s01 _ _ (prefix_sound valid1600) r22s01_check h
  · exact cell_bounds _ j r22s02 _ _ (prefix_sound valid1736) r22s02_check h
  · exact cell_bounds _ j r22s03 _ _ (prefix_sound valid1877) r22s03_check h
  · exact cell_bounds _ j r22s04 _ _ (prefix_sound valid2068) r22s04_check h
  · exact cell_bounds _ j r22s05 _ _ (prefix_sound valid2226) r22s05_check h

theorem row22_cells (j : Fin (cellCount 21)) :
    RootCellBound 21 j ∧ MarkedCellBound 21 j := dispatched (which j) j (covered j)
theorem row22_columns : RootColumn 21 ∧ MarkedColumn 21 :=
  columns_of_cell_bounds _ row22_cells

end LegendreP2.Proofs.H23
