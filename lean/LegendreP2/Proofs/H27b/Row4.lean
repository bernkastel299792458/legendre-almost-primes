import LegendreP2.Proofs.H27b.RootRow4
import LegendreP2.Proofs.H27b.MarkedRow4

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S4_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 4 (rootModel 4 rootBook4) :=
  rootBasePaid 4 _ (fun _ => rfl) pe rs

theorem S4_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 4 (rootModel 4 rootBook4) :=
  rootMain4 pe

theorem S4_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 4 (rootModel 4 rootBook4) :=
  rootError4 pe

theorem S4_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 4 (markedModel 4 markedBook4) :=
  (markedCheck_sound pe 4 markedBook4 markedCheck4).1

theorem S4_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 4 (markedModel 4 markedBook4) true :=
  (markedCheck_sound pe 4 markedBook4 markedCheck4).2 true

theorem S4_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 4 (markedModel 4 markedBook4) false :=
  (markedCheck_sound pe 4 markedBook4 markedCheck4).2 false

theorem S4_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[0]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[1]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[2]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[3]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[4]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[5]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[6]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[7]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[8]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[9]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[10]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[11]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[12]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[13]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[14]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[15]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[16]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[17]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[18]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[19]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[20]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[21]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[22]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[23]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[24]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[25]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[26]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[27]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[28]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[29]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[30]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[31]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[32]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[33]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[34]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[35]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[36]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[37]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[38]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[39]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[40]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[41]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R42 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[42]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R43 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[43]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R44 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[44]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R45 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[45]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R46 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[46]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R47 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[47]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R48 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[48]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R49 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[49]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_R50 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 4 (rootModel 4 rootBook4) ((s5Grid 4).deduct[50]'(by decide)) :=
  rootCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[0]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[1]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[2]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[3]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[4]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[5]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[6]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[7]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[8]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[9]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[10]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[11]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[12]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

theorem S4_M13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 4 (markedModel 4 markedBook4) ((s5Grid 4).marked[13]'(by decide)) :=
  markedCells4 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
