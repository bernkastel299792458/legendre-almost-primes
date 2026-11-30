import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row20Part00
import LegendreP2.Proofs.H23.Scan00

/-! S9 §4. Both columns of row 20. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 19)) : Fin 6 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5] : Array (Fin 6))[j.val]!

private def receipt (a : Fin 6) : CellReceipt :=
  (#[r20s00, r20s01, r20s02, r20s03, r20s04, r20s05])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 19),
    (receipt (which j)).slab.CoversCell 19 j := by decide +kernel

private theorem dispatched (a : Fin 6) (j : Fin (cellCount 19))
    (h : (receipt a).slab.CoversCell 19 j) :
    RootCellBound 19 j ∧ MarkedCellBound 19 j := by
  fin_cases a
  · exact cell_bounds _ j r20s00 _ _ (prefix_sound valid613) r20s00_check h
  · exact cell_bounds _ j r20s01 _ _ (prefix_sound valid677) r20s01_check h
  · exact cell_bounds _ j r20s02 _ _ (prefix_sound valid741) r20s02_check h
  · exact cell_bounds _ j r20s03 _ _ (prefix_sound valid825) r20s03_check h
  · exact cell_bounds _ j r20s04 _ _ (prefix_sound valid910) r20s04_check h
  · exact cell_bounds _ j r20s05 _ _ (prefix_sound valid921) r20s05_check h

theorem row20_cells (j : Fin (cellCount 19)) :
    RootCellBound 19 j ∧ MarkedCellBound 19 j := dispatched (which j) j (covered j)
theorem row20_columns : RootColumn 19 ∧ MarkedColumn 19 :=
  columns_of_cell_bounds _ row20_cells

end LegendreP2.Proofs.H23
