import LegendreP2.Proofs.H23.Checker
import LegendreP2.Proofs.H23.Row30Part00
import LegendreP2.Proofs.H23.Row30Part01
import LegendreP2.Proofs.H23.Row30Part02
import LegendreP2.Proofs.H23.Row30Part03
import LegendreP2.Proofs.H23.Row30Part04
import LegendreP2.Proofs.H23.Row30Part05
import LegendreP2.Proofs.H23.Scan06
import LegendreP2.Proofs.H23.Scan07
import LegendreP2.Proofs.H23.Scan08

/-! S9 §4. Both columns of row 30. -/

namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def which (j : Fin (cellCount 29)) : Fin 42 :=
  (#[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 34, 34, 35, 35, 35, 35, 35, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 41, 41, 41] : Array (Fin 42))[j.val]!

private def receipt (a : Fin 42) : CellReceipt :=
  (#[r30s00, r30s01, r30s02, r30s03, r30s04, r30s05, r30s06, r30s07, r30s08, r30s09, r30s10, r30s11, r30s12, r30s13, r30s14, r30s15, r30s16, r30s17, r30s18, r30s19, r30s20, r30s21, r30s22, r30s23, r30s24, r30s25, r30s26, r30s27, r30s28, r30s29, r30s30, r30s31, r30s32, r30s33, r30s34, r30s35, r30s36, r30s37, r30s38, r30s39, r30s40, r30s41])[a.val]'(by exact a.isLt)

private theorem covered : ∀ j : Fin (cellCount 29),
    (receipt (which j)).slab.CoversCell 29 j := by decide +kernel

private theorem dispatched (a : Fin 42) (j : Fin (cellCount 29))
    (h : (receipt a).slab.CoversCell 29 j) :
    RootCellBound 29 j ∧ MarkedCellBound 29 j := by
  fin_cases a
  · exact cell_bounds _ j r30s00 _ _ (prefix_sound valid17178) r30s00_check h
  · exact cell_bounds _ j r30s01 _ _ (prefix_sound valid17402) r30s01_check h
  · exact cell_bounds _ j r30s02 _ _ (prefix_sound valid17629) r30s02_check h
  · exact cell_bounds _ j r30s03 _ _ (prefix_sound valid17858) r30s03_check h
  · exact cell_bounds _ j r30s04 _ _ (prefix_sound valid18091) r30s04_check h
  · exact cell_bounds _ j r30s05 _ _ (prefix_sound valid18268) r30s05_check h
  · exact cell_bounds _ j r30s06 _ _ (prefix_sound valid18446) r30s06_check h
  · exact cell_bounds _ j r30s07 _ _ (prefix_sound valid18747) r30s07_check h
  · exact cell_bounds _ j r30s08 _ _ (prefix_sound valid19115) r30s08_check h
  · exact cell_bounds _ j r30s09 _ _ (prefix_sound valid19427) r30s09_check h
  · exact cell_bounds _ j r30s10 _ _ (prefix_sound valid19744) r30s10_check h
  · exact cell_bounds _ j r30s11 _ _ (prefix_sound valid20066) r30s11_check h
  · exact cell_bounds _ j r30s12 _ _ (prefix_sound valid20393) r30s12_check h
  · exact cell_bounds _ j r30s13 _ _ (prefix_sound valid20726) r30s13_check h
  · exact cell_bounds _ j r30s14 _ _ (prefix_sound valid21064) r30s14_check h
  · exact cell_bounds _ j r30s15 _ _ (prefix_sound valid21339) r30s15_check h
  · exact cell_bounds _ j r30s16 _ _ (prefix_sound valid21687) r30s16_check h
  · exact cell_bounds _ j r30s17 _ _ (prefix_sound valid22041) r30s17_check h
  · exact cell_bounds _ j r30s18 _ _ (prefix_sound valid22401) r30s18_check h
  · exact cell_bounds _ j r30s19 _ _ (prefix_sound valid22766) r30s19_check h
  · exact cell_bounds _ j r30s20 _ _ (prefix_sound valid23063) r30s20_check h
  · exact cell_bounds _ j r30s21 _ _ (prefix_sound valid23364) r30s21_check h
  · exact cell_bounds _ j r30s22 _ _ (prefix_sound valid23668) r30s22_check h
  · exact cell_bounds _ j r30s23 _ _ (prefix_sound valid23977) r30s23_check h
  · exact cell_bounds _ j r30s24 _ _ (prefix_sound valid24211) r30s24_check h
  · exact cell_bounds _ j r30s25 _ _ (prefix_sound valid24526) r30s25_check h
  · exact cell_bounds _ j r30s26 _ _ (prefix_sound valid24926) r30s26_check h
  · exact cell_bounds _ j r30s27 _ _ (prefix_sound valid25333) r30s27_check h
  · exact cell_bounds _ j r30s28 _ _ (prefix_sound valid25747) r30s28_check h
  · exact cell_bounds _ j r30s29 _ _ (prefix_sound valid26167) r30s29_check h
  · exact cell_bounds _ j r30s30 _ _ (prefix_sound valid26594) r30s30_check h
  · exact cell_bounds _ j r30s31 _ _ (prefix_sound valid26940) r30s31_check h
  · exact cell_bounds _ j r30s32 _ _ (prefix_sound valid27380) r30s32_check h
  · exact cell_bounds _ j r30s33 _ _ (prefix_sound valid27827) r30s33_check h
  · exact cell_bounds _ j r30s34 _ _ (prefix_sound valid28281) r30s34_check h
  · exact cell_bounds _ j r30s35 _ _ (prefix_sound valid28742) r30s35_check h
  · exact cell_bounds _ j r30s36 _ _ (prefix_sound valid29211) r30s36_check h
  · exact cell_bounds _ j r30s37 _ _ (prefix_sound valid29688) r30s37_check h
  · exact cell_bounds _ j r30s38 _ _ (prefix_sound valid30173) r30s38_check h
  · exact cell_bounds _ j r30s39 _ _ (prefix_sound valid30764) r30s39_check h
  · exact cell_bounds _ j r30s40 _ _ (prefix_sound valid31267) r30s40_check h
  · exact cell_bounds _ j r30s41 _ _ (prefix_sound valid31572) r30s41_check h

theorem row30_cells (j : Fin (cellCount 29)) :
    RootCellBound 29 j ∧ MarkedCellBound 29 j := dispatched (which j) j (covered j)
theorem row30_columns : RootColumn 29 ∧ MarkedColumn 29 :=
  columns_of_cell_bounds _ row30_cells

end LegendreP2.Proofs.H23
