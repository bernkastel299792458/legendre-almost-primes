import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row29Part00
import LegendreP2.Proofs.H23.Row29Part01
import LegendreP2.Proofs.H23.Row29Part02
import LegendreP2.Proofs.H23.Scan03
import LegendreP2.Proofs.H23.Scan04
import LegendreP2.Proofs.H23.Scan05
import LegendreP2.Proofs.H23.Scan06

/-! S9 §4. Both columns of row 29. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 28)) : Fin 36 :=
  (#[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35] : Array (Fin 36))[j.val]!

private def receipt (a : Fin 36) : CellReceipt :=
  (#[r29s00, r29s01, r29s02, r29s03, r29s04, r29s05, r29s06, r29s07, r29s08, r29s09, r29s10, r29s11, r29s12, r29s13, r29s14, r29s15, r29s16, r29s17, r29s18, r29s19, r29s20, r29s21, r29s22, r29s23, r29s24, r29s25, r29s26, r29s27, r29s28, r29s29, r29s30, r29s31, r29s32, r29s33, r29s34, r29s35])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 28),
    (receipt (which j)).slab.CoversCell 28 j := by decide +kernel

private theorem dispatched (a : Fin 36) (j : Fin (cellCount 28))
    (h : (receipt a).slab.CoversCell 28 j) :
    RootCellBound 28 j ∧ MarkedCellBound 28 j := by
  fin_cases a
  · exact cell_bounds _ j r29s00 _ _ (prefix_sound valid9256) r29s00_check h
  · exact cell_bounds _ j r29s01 _ _ (prefix_sound valid9407) r29s01_check h
  · exact cell_bounds _ j r29s02 _ _ (prefix_sound valid9530) r29s02_check h
  · exact cell_bounds _ j r29s03 _ _ (prefix_sound valid9685) r29s03_check h
  · exact cell_bounds _ j r29s04 _ _ (prefix_sound valid9812) r29s04_check h
  · exact cell_bounds _ j r29s05 _ _ (prefix_sound valid9939) r29s05_check h
  · exact cell_bounds _ j r29s06 _ _ (prefix_sound valid10069) r29s06_check h
  · exact cell_bounds _ j r29s07 _ _ (prefix_sound valid10200) r29s07_check h
  · exact cell_bounds _ j r29s08 _ _ (prefix_sound valid10333) r29s08_check h
  · exact cell_bounds _ j r29s09 _ _ (prefix_sound valid10468) r29s09_check h
  · exact cell_bounds _ j r29s10 _ _ (prefix_sound valid10639) r29s10_check h
  · exact cell_bounds _ j r29s11 _ _ (prefix_sound valid10847) r29s11_check h
  · exact cell_bounds _ j r29s12 _ _ (prefix_sound valid11060) r29s12_check h
  · exact cell_bounds _ j r29s13 _ _ (prefix_sound valid11277) r29s13_check h
  · exact cell_bounds _ j r29s14 _ _ (prefix_sound valid11461) r29s14_check h
  · exact cell_bounds _ j r29s15 _ _ (prefix_sound valid11686) r29s15_check h
  · exact cell_bounds _ j r29s16 _ _ (prefix_sound valid11915) r29s16_check h
  · exact cell_bounds _ j r29s17 _ _ (prefix_sound valid12149) r29s17_check h
  · exact cell_bounds _ j r29s18 _ _ (prefix_sound valid12427) r29s18_check h
  · exact cell_bounds _ j r29s19 _ _ (prefix_sound valid12630) r29s19_check h
  · exact cell_bounds _ j r29s20 _ _ (prefix_sound valid12878) r29s20_check h
  · exact cell_bounds _ j r29s21 _ _ (prefix_sound valid13088) r29s21_check h
  · exact cell_bounds _ j r29s22 _ _ (prefix_sound valid13301) r29s22_check h
  · exact cell_bounds _ j r29s23 _ _ (prefix_sound valid13562) r29s23_check h
  · exact cell_bounds _ j r29s24 _ _ (prefix_sound valid13784) r29s24_check h
  · exact cell_bounds _ j r29s25 _ _ (prefix_sound valid14054) r29s25_check h
  · exact cell_bounds _ j r29s26 _ _ (prefix_sound valid14376) r29s26_check h
  · exact cell_bounds _ j r29s27 _ _ (prefix_sound valid14706) r29s27_check h
  · exact cell_bounds _ j r29s28 _ _ (prefix_sound valid14994) r29s28_check h
  · exact cell_bounds _ j r29s29 _ _ (prefix_sound valid15288) r29s29_check h
  · exact cell_bounds _ j r29s30 _ _ (prefix_sound valid15538) r29s30_check h
  · exact cell_bounds _ j r29s31 _ _ (prefix_sound valid15791) r29s31_check h
  · exact cell_bounds _ j r29s32 _ _ (prefix_sound valid16049) r29s32_check h
  · exact cell_bounds _ j r29s33 _ _ (prefix_sound valid16364) r29s33_check h
  · exact cell_bounds _ j r29s34 _ _ (prefix_sound valid16685) r29s34_check h
  · exact cell_bounds _ j r29s35 _ _ (prefix_sound valid16957) r29s35_check h

theorem row29_cells (j : Fin (cellCount 28)) :
    RootCellBound 28 j ∧ MarkedCellBound 28 j := dispatched (which j) j (covered j)
theorem row29_columns : RootColumn 28 ∧ MarkedColumn 28 :=
  columns_of_cell_bounds _ row29_cells

end LegendreP2.Proofs.H23
