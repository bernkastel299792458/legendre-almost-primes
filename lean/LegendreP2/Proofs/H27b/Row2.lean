import LegendreP2.Proofs.H27b.RootRow2
import LegendreP2.Proofs.H27b.MarkedRow2

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S2_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 2 (rootModel 2 rootBook2) :=
  rootBasePaid 2 _ (fun _ => rfl) pe rs

theorem S2_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 2 (rootModel 2 rootBook2) :=
  rootMain2 pe

theorem S2_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 2 (rootModel 2 rootBook2) :=
  rootError2 pe

theorem S2_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 2 (markedModel 2 markedBook2) :=
  (markedCheck_sound pe 2 markedBook2 markedCheck2).1

theorem S2_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 2 (markedModel 2 markedBook2) true :=
  (markedCheck_sound pe 2 markedBook2 markedCheck2).2 true

theorem S2_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 2 (markedModel 2 markedBook2) false :=
  (markedCheck_sound pe 2 markedBook2 markedCheck2).2 false

theorem S2_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[0]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[1]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[2]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[3]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[4]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[5]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[6]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[7]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[8]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[9]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[10]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[11]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[12]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[13]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[14]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[15]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[16]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[17]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[18]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[19]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[20]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[21]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[22]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[23]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[24]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[25]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[26]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[27]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[28]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[29]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[30]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[31]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[32]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[33]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[34]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[35]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[36]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[37]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[38]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[39]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[40]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[41]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R42 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[42]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R43 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[43]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R44 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[44]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R45 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[45]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R46 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[46]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R47 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[47]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R48 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[48]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R49 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[49]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_R50 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 2 (rootModel 2 rootBook2) ((s5Grid 2).deduct[50]'(by decide)) :=
  rootCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[0]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[1]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[2]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[3]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[4]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[5]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[6]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[7]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[8]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[9]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[10]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[11]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[12]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

theorem S2_M13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 2 (markedModel 2 markedBook2) ((s5Grid 2).marked[13]'(by decide)) :=
  markedCells2 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
