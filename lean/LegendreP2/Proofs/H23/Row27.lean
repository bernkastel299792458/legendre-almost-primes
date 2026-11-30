import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row27Part00
import LegendreP2.Proofs.H23.Scan03
import LegendreP2.Proofs.H23.Scan04

/-! S9 §4. Both columns of row 27. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 26)) : Fin 17 :=
  (#[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16] : Array (Fin 17))[j.val]!

private def receipt (a : Fin 17) : CellReceipt :=
  (#[r27s00, r27s01, r27s02, r27s03, r27s04, r27s05, r27s06, r27s07, r27s08, r27s09, r27s10, r27s11, r27s12, r27s13, r27s14, r27s15, r27s16])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 26),
    (receipt (which j)).slab.CoversCell 26 j := by decide +kernel

private theorem dispatched (a : Fin 17) (j : Fin (cellCount 26))
    (h : (receipt a).slab.CoversCell 26 j) :
    RootCellBound 26 j ∧ MarkedCellBound 26 j := by
  fin_cases a
  · exact cell_bounds _ j r27s00 _ _ (prefix_sound valid6322) r27s00_check h
  · exact cell_bounds _ j r27s01 _ _ (prefix_sound valid6547) r27s01_check h
  · exact cell_bounds _ j r27s02 _ _ (prefix_sound valid6780) r27s02_check h
  · exact cell_bounds _ j r27s03 _ _ (prefix_sound valid6972) r27s03_check h
  · exact cell_bounds _ j r27s04 _ _ (prefix_sound valid7195) r27s04_check h
  · exact cell_bounds _ j r27s05 _ _ (prefix_sound valid7451) r27s05_check h
  · exact cell_bounds _ j r27s06 _ _ (prefix_sound valid7716) r27s06_check h
  · exact cell_bounds _ j r27s07 _ _ (prefix_sound valid7991) r27s07_check h
  · exact cell_bounds _ j r27s08 _ _ (prefix_sound valid8275) r27s08_check h
  · exact cell_bounds _ j r27s09 _ _ (prefix_sound valid8570) r27s09_check h
  · exact cell_bounds _ j r27s10 _ _ (prefix_sound valid8906) r27s10_check h
  · exact cell_bounds _ j r27s11 _ _ (prefix_sound valid9223) r27s11_check h
  · exact cell_bounds _ j r27s12 _ _ (prefix_sound valid9517) r27s12_check h
  · exact cell_bounds _ j r27s13 _ _ (prefix_sound valid9822) r27s13_check h
  · exact cell_bounds _ j r27s14 _ _ (prefix_sound valid10136) r27s14_check h
  · exact cell_bounds _ j r27s15 _ _ (prefix_sound valid10496) r27s15_check h
  · exact cell_bounds _ j r27s16 _ _ (prefix_sound valid10794) r27s16_check h

theorem row27_cells (j : Fin (cellCount 26)) :
    RootCellBound 26 j ∧ MarkedCellBound 26 j := dispatched (which j) j (covered j)
theorem row27_columns : RootColumn 26 ∧ MarkedColumn 26 :=
  columns_of_cell_bounds _ row27_cells

end LegendreP2.Proofs.H23
