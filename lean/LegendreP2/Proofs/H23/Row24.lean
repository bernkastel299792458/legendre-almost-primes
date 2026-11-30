import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row24Part00
import LegendreP2.Proofs.H23.Scan01
import LegendreP2.Proofs.H23.Scan02

/-! S9 §4. Both columns of row 24. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 23)) : Fin 13 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12] : Array (Fin 13))[j.val]!

private def receipt (a : Fin 13) : CellReceipt :=
  (#[r24s00, r24s01, r24s02, r24s03, r24s04, r24s05, r24s06, r24s07, r24s08, r24s09, r24s10, r24s11, r24s12])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 23),
    (receipt (which j)).slab.CoversCell 23 j := by decide +kernel

private theorem dispatched (a : Fin 13) (j : Fin (cellCount 23))
    (h : (receipt a).slab.CoversCell 23 j) :
    RootCellBound 23 j ∧ MarkedCellBound 23 j := by
  fin_cases a
  · exact cell_bounds _ j r24s00 _ _ (prefix_sound valid1928) r24s00_check h
  · exact cell_bounds _ j r24s01 _ _ (prefix_sound valid1998) r24s01_check h
  · exact cell_bounds _ j r24s02 _ _ (prefix_sound valid2078) r24s02_check h
  · exact cell_bounds _ j r24s03 _ _ (prefix_sound valid2138) r24s03_check h
  · exact cell_bounds _ j r24s04 _ _ (prefix_sound valid2239) r24s04_check h
  · exact cell_bounds _ j r24s05 _ _ (prefix_sound valid2337) r24s05_check h
  · exact cell_bounds _ j r24s06 _ _ (prefix_sound valid2413) r24s06_check h
  · exact cell_bounds _ j r24s07 _ _ (prefix_sound valid2501) r24s07_check h
  · exact cell_bounds _ j r24s08 _ _ (prefix_sound valid2628) r24s08_check h
  · exact cell_bounds _ j r24s09 _ _ (prefix_sound valid2724) r24s09_check h
  · exact cell_bounds _ j r24s10 _ _ (prefix_sound valid2812) r24s10_check h
  · exact cell_bounds _ j r24s11 _ _ (prefix_sound valid2904) r24s11_check h
  · exact cell_bounds _ j r24s12 _ _ (prefix_sound valid2914) r24s12_check h

theorem row24_cells (j : Fin (cellCount 23)) :
    RootCellBound 23 j ∧ MarkedCellBound 23 j := dispatched (which j) j (covered j)
theorem row24_columns : RootColumn 23 ∧ MarkedColumn 23 :=
  columns_of_cell_bounds _ row24_cells

end LegendreP2.Proofs.H23
