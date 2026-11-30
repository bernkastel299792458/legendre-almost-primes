import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row14Part00
import LegendreP2.Proofs.H23.LowScan

/-! S9 §4. Both columns of row 14. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 13)) : Fin 2 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Array (Fin 2))[j.val]!

private def receipt (a : Fin 2) : CellReceipt :=
  (#[r14s00, r14s01])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 13),
    (receipt (which j)).slab.CoversCell 13 j := by decide +kernel

private theorem dispatched (a : Fin 2) (j : Fin (cellCount 13))
    (h : (receipt a).slab.CoversCell 13 j) :
    RootCellBound 13 j ∧ MarkedCellBound 13 j := by
  fin_cases a
  · exact cell_bounds _ j r14s00 _ _ (prefix_sound valid146) r14s00_check h
  · exact cell_bounds _ j r14s01 _ _ (prefix_sound valid176) r14s01_check h

theorem row14_cells (j : Fin (cellCount 13)) :
    RootCellBound 13 j ∧ MarkedCellBound 13 j := dispatched (which j) j (covered j)
theorem row14_columns : RootColumn 13 ∧ MarkedColumn 13 :=
  columns_of_cell_bounds _ row14_cells

end LegendreP2.Proofs.H23
