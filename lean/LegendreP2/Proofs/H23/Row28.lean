import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row28Part00
import LegendreP2.Proofs.H23.Scan03
import LegendreP2.Proofs.H23.Scan04
import LegendreP2.Proofs.H23.Scan05

/-! S9 §4. Both columns of row 28. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 27)) : Fin 22 :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21] : Array (Fin 22))[j.val]!

private def receipt (a : Fin 22) : CellReceipt :=
  (#[r28s00, r28s01, r28s02, r28s03, r28s04, r28s05, r28s06, r28s07, r28s08, r28s09, r28s10, r28s11, r28s12, r28s13, r28s14, r28s15, r28s16, r28s17, r28s18, r28s19, r28s20, r28s21])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 27),
    (receipt (which j)).slab.CoversCell 27 j := by decide +kernel

private theorem dispatched (a : Fin 22) (j : Fin (cellCount 27))
    (h : (receipt a).slab.CoversCell 27 j) :
    RootCellBound 27 j ∧ MarkedCellBound 27 j := by
  fin_cases a
  · exact cell_bounds _ j r28s00 _ _ (prefix_sound valid8599) r28s00_check h
  · exact cell_bounds _ j r28s01 _ _ (prefix_sound valid8806) r28s01_check h
  · exact cell_bounds _ j r28s02 _ _ (prefix_sound valid9018) r28s02_check h
  · exact cell_bounds _ j r28s03 _ _ (prefix_sound valid9267) r28s03_check h
  · exact cell_bounds _ j r28s04 _ _ (prefix_sound valid9490) r28s04_check h
  · exact cell_bounds _ j r28s05 _ _ (prefix_sound valid9718) r28s05_check h
  · exact cell_bounds _ j r28s06 _ _ (prefix_sound valid9919) r28s06_check h
  · exact cell_bounds _ j r28s07 _ _ (prefix_sound valid10157) r28s07_check h
  · exact cell_bounds _ j r28s08 _ _ (prefix_sound valid10367) r28s08_check h
  · exact cell_bounds _ j r28s09 _ _ (prefix_sound valid10580) r28s09_check h
  · exact cell_bounds _ j r28s10 _ _ (prefix_sound valid10872) r28s10_check h
  · exact cell_bounds _ j r28s11 _ _ (prefix_sound valid11172) r28s11_check h
  · exact cell_bounds _ j r28s12 _ _ (prefix_sound valid11480) r28s12_check h
  · exact cell_bounds _ j r28s13 _ _ (prefix_sound valid11796) r28s13_check h
  · exact cell_bounds _ j r28s14 _ _ (prefix_sound valid12121) r28s14_check h
  · exact cell_bounds _ j r28s15 _ _ (prefix_sound valid12455) r28s15_check h
  · exact cell_bounds _ j r28s16 _ _ (prefix_sound valid12799) r28s16_check h
  · exact cell_bounds _ j r28s17 _ _ (prefix_sound valid13152) r28s17_check h
  · exact cell_bounds _ j r28s18 _ _ (prefix_sound valid13514) r28s18_check h
  · exact cell_bounds _ j r28s19 _ _ (prefix_sound valid13840) r28s19_check h
  · exact cell_bounds _ j r28s20 _ _ (prefix_sound valid14221) r28s20_check h
  · exact cell_bounds _ j r28s21 _ _ (prefix_sound valid14367) r28s21_check h

theorem row28_cells (j : Fin (cellCount 27)) :
    RootCellBound 27 j ∧ MarkedCellBound 27 j := dispatched (which j) j (covered j)
theorem row28_columns : RootColumn 27 ∧ MarkedColumn 27 :=
  columns_of_cell_bounds _ row28_cells

end LegendreP2.Proofs.H23
