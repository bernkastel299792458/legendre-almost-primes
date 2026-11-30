import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row17Part00
import LegendreP2.Proofs.H23.LowScan

/-! S9 §4. Both columns of row 17. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 16)) : Fin 3 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] : Array (Fin 3))[j.val]!

private def receipt (a : Fin 3) : CellReceipt :=
  (#[r17s00, r17s01, r17s02])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 16),
    (receipt (which j)).slab.CoversCell 16 j := by decide +kernel

private theorem dispatched (a : Fin 3) (j : Fin (cellCount 16))
    (h : (receipt a).slab.CoversCell 16 j) :
    RootCellBound 16 j ∧ MarkedCellBound 16 j := by
  fin_cases a
  · exact cell_bounds _ j r17s00 _ _ (prefix_sound valid281) r17s00_check h
  · exact cell_bounds _ j r17s01 _ _ (prefix_sound valid346) r17s01_check h
  · exact cell_bounds _ j r17s02 _ _ (prefix_sound valid358) r17s02_check h

theorem row17_cells (j : Fin (cellCount 16)) :
    RootCellBound 16 j ∧ MarkedCellBound 16 j := dispatched (which j) j (covered j)
theorem row17_columns : RootColumn 16 ∧ MarkedColumn 16 :=
  columns_of_cell_bounds _ row17_cells

end LegendreP2.Proofs.H23
