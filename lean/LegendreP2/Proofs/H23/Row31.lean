import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row31Part00
import LegendreP2.Proofs.H23.Row31Part01
import LegendreP2.Proofs.H23.Row31Part02
import LegendreP2.Proofs.H23.Row31Part03
import LegendreP2.Proofs.H23.Row31Part04
import LegendreP2.Proofs.H23.Row31Part05
import LegendreP2.Proofs.H23.Scan08
import LegendreP2.Proofs.H23.Scan09
import LegendreP2.Proofs.H23.Scan10
import LegendreP2.Proofs.H23.Scan11

/-! S9 §4. Both columns of row 31. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 30)) : Fin 41 :=
  (#[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40] : Array (Fin 41))[j.val]!

private def receipt (a : Fin 41) : CellReceipt :=
  (#[r31s00, r31s01, r31s02, r31s03, r31s04, r31s05, r31s06, r31s07, r31s08, r31s09, r31s10, r31s11, r31s12, r31s13, r31s14, r31s15, r31s16, r31s17, r31s18, r31s19, r31s20, r31s21, r31s22, r31s23, r31s24, r31s25, r31s26, r31s27, r31s28, r31s29, r31s30, r31s31, r31s32, r31s33, r31s34, r31s35, r31s36, r31s37, r31s38, r31s39, r31s40])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 30),
    (receipt (which j)).slab.CoversCell 30 j := by decide +kernel

private theorem dispatched (a : Fin 41) (j : Fin (cellCount 30))
    (h : (receipt a).slab.CoversCell 30 j) :
    RootCellBound 30 j ∧ MarkedCellBound 30 j := by
  fin_cases a
  · exact cell_bounds _ j r31s00 _ _ (prefix_sound valid31983) r31s00_check h
  · exact cell_bounds _ j r31s01 _ _ (prefix_sound valid32400) r31s01_check h
  · exact cell_bounds _ j r31s02 _ _ (prefix_sound valid32822) r31s02_check h
  · exact cell_bounds _ j r31s03 _ _ (prefix_sound valid33250) r31s03_check h
  · exact cell_bounds _ j r31s04 _ _ (prefix_sound valid33684) r31s04_check h
  · exact cell_bounds _ j r31s05 _ _ (prefix_sound valid34123) r31s05_check h
  · exact cell_bounds _ j r31s06 _ _ (prefix_sound valid34567) r31s06_check h
  · exact cell_bounds _ j r31s07 _ _ (prefix_sound valid35018) r31s07_check h
  · exact cell_bounds _ j r31s08 _ _ (prefix_sound valid35474) r31s08_check h
  · exact cell_bounds _ j r31s09 _ _ (prefix_sound valid35937) r31s09_check h
  · exact cell_bounds _ j r31s10 _ _ (prefix_sound valid36405) r31s10_check h
  · exact cell_bounds _ j r31s11 _ _ (prefix_sound valid36760) r31s11_check h
  · exact cell_bounds _ j r31s12 _ _ (prefix_sound valid37119) r31s12_check h
  · exact cell_bounds _ j r31s13 _ _ (prefix_sound valid37481) r31s13_check h
  · exact cell_bounds _ j r31s14 _ _ (prefix_sound valid37847) r31s14_check h
  · exact cell_bounds _ j r31s15 _ _ (prefix_sound valid38341) r31s15_check h
  · exact cell_bounds _ j r31s16 _ _ (prefix_sound valid38840) r31s16_check h
  · exact cell_bounds _ j r31s17 _ _ (prefix_sound valid39347) r31s17_check h
  · exact cell_bounds _ j r31s18 _ _ (prefix_sound valid39859) r31s18_check h
  · exact cell_bounds _ j r31s19 _ _ (prefix_sound valid40379) r31s19_check h
  · exact cell_bounds _ j r31s20 _ _ (prefix_sound valid40905) r31s20_check h
  · exact cell_bounds _ j r31s21 _ _ (prefix_sound valid41438) r31s21_check h
  · exact cell_bounds _ j r31s22 _ _ (prefix_sound valid41978) r31s22_check h
  · exact cell_bounds _ j r31s23 _ _ (prefix_sound valid42388) r31s23_check h
  · exact cell_bounds _ j r31s24 _ _ (prefix_sound valid42802) r31s24_check h
  · exact cell_bounds _ j r31s25 _ _ (prefix_sound valid43220) r31s25_check h
  · exact cell_bounds _ j r31s26 _ _ (prefix_sound valid43641) r31s26_check h
  · exact cell_bounds _ j r31s27 _ _ (prefix_sound valid44210) r31s27_check h
  · exact cell_bounds _ j r31s28 _ _ (prefix_sound valid44786) r31s28_check h
  · exact cell_bounds _ j r31s29 _ _ (prefix_sound valid45370) r31s29_check h
  · exact cell_bounds _ j r31s30 _ _ (prefix_sound valid45962) r31s30_check h
  · exact cell_bounds _ j r31s31 _ _ (prefix_sound valid46561) r31s31_check h
  · exact cell_bounds _ j r31s32 _ _ (prefix_sound valid47320) r31s32_check h
  · exact cell_bounds _ j r31s33 _ _ (prefix_sound valid47937) r31s33_check h
  · exact cell_bounds _ j r31s34 _ _ (prefix_sound valid48562) r31s34_check h
  · exact cell_bounds _ j r31s35 _ _ (prefix_sound valid49195) r31s35_check h
  · exact cell_bounds _ j r31s36 _ _ (prefix_sound valid49836) r31s36_check h
  · exact cell_bounds _ j r31s37 _ _ (prefix_sound valid50486) r31s37_check h
  · exact cell_bounds _ j r31s38 _ _ (prefix_sound valid51310) r31s38_check h
  · exact cell_bounds _ j r31s39 _ _ (prefix_sound valid52147) r31s39_check h
  · exact cell_bounds _ j r31s40 _ _ (prefix_sound valid52998) r31s40_check h

theorem row31_cells (j : Fin (cellCount 30)) :
    RootCellBound 30 j ∧ MarkedCellBound 30 j := dispatched (which j) j (covered j)
theorem row31_columns : RootColumn 30 ∧ MarkedColumn 30 :=
  columns_of_cell_bounds _ row31_cells

end LegendreP2.Proofs.H23
