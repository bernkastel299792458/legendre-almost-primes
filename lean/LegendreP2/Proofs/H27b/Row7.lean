import LegendreP2.Proofs.H27b.RootRow7
import LegendreP2.Proofs.H27b.MarkedRow7

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S7_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 7 (rootModel 7 rootBook7) :=
  rootBasePaid 7 _ (fun _ => rfl) pe rs

theorem S7_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 7 (rootModel 7 rootBook7) :=
  rootMain7 pe

theorem S7_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 7 (rootModel 7 rootBook7) :=
  rootError7 pe

theorem S7_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 7 (markedModel 7 markedBook7) :=
  (markedCheck_sound pe 7 markedBook7 markedCheck7).1

theorem S7_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 7 (markedModel 7 markedBook7) true :=
  (markedCheck_sound pe 7 markedBook7 markedCheck7).2 true

theorem S7_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 7 (markedModel 7 markedBook7) false :=
  (markedCheck_sound pe 7 markedBook7 markedCheck7).2 false

theorem S7_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[0]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[1]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[2]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[3]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[4]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[5]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[6]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[7]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[8]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[9]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[10]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[11]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[12]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[13]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[14]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[15]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[16]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[17]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[18]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[19]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[20]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[21]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[22]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[23]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[24]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[25]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[26]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[27]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[28]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[29]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[30]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[31]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[32]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[33]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[34]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[35]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[36]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[37]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[38]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[39]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[40]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 7 (rootModel 7 rootBook7) ((s5Grid 7).deduct[41]'(by decide)) :=
  rootCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[0]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[1]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[2]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[3]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[4]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[5]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[6]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[7]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[8]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[9]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[10]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

theorem S7_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 7 (markedModel 7 markedBook7) ((s5Grid 7).marked[11]'(by decide)) :=
  markedCells7 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
