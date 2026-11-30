import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row25Part00
import LegendreP2.Proofs.H23.Scan02

/-! S9 §4. Both columns of row 25. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 24)) : Fin 12 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11] : Array (Fin 12))[j.val]!

private def receipt (a : Fin 12) : CellReceipt :=
  (#[r25s00, r25s01, r25s02, r25s03, r25s04, r25s05, r25s06, r25s07, r25s08, r25s09, r25s10, r25s11])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 24),
    (receipt (which j)).slab.CoversCell 24 j := by decide +kernel

private theorem dispatched (a : Fin 12) (j : Fin (cellCount 24))
    (h : (receipt a).slab.CoversCell 24 j) :
    RootCellBound 24 j ∧ MarkedCellBound 24 j := by
  fin_cases a
  · exact cell_bounds _ j r25s00 _ _ (prefix_sound valid3020) r25s00_check h
  · exact cell_bounds _ j r25s01 _ _ (prefix_sound valid3163) r25s01_check h
  · exact cell_bounds _ j r25s02 _ _ (prefix_sound valid3301) r25s02_check h
  · exact cell_bounds _ j r25s03 _ _ (prefix_sound valid3445) r25s03_check h
  · exact cell_bounds _ j r25s04 _ _ (prefix_sound valid3583) r25s04_check h
  · exact cell_bounds _ j r25s05 _ _ (prefix_sound valid3713) r25s05_check h
  · exact cell_bounds _ j r25s06 _ _ (prefix_sound valid3847) r25s06_check h
  · exact cell_bounds _ j r25s07 _ _ (prefix_sound valid4001) r25s07_check h
  · exact cell_bounds _ j r25s08 _ _ (prefix_sound valid4146) r25s08_check h
  · exact cell_bounds _ j r25s09 _ _ (prefix_sound valid4296) r25s09_check h
  · exact cell_bounds _ j r25s10 _ _ (prefix_sound valid4468) r25s10_check h
  · exact cell_bounds _ j r25s11 _ _ (prefix_sound valid4597) r25s11_check h

theorem row25_cells (j : Fin (cellCount 24)) :
    RootCellBound 24 j ∧ MarkedCellBound 24 j := dispatched (which j) j (covered j)
theorem row25_columns : RootColumn 24 ∧ MarkedColumn 24 :=
  columns_of_cell_bounds _ row25_cells

end LegendreP2.Proofs.H23
