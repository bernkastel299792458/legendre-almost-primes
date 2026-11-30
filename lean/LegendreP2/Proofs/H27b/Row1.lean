import LegendreP2.Proofs.H27b.RootRow1
import LegendreP2.Proofs.H27b.MarkedRow1

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S1_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 1 (rootModel 1 rootBook1) :=
  rootBasePaid 1 _ (fun _ => rfl) pe rs

theorem S1_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 1 (rootModel 1 rootBook1) :=
  rootMain1 pe

theorem S1_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 1 (rootModel 1 rootBook1) :=
  rootError1 pe

theorem S1_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 1 (markedModel 1 markedBook1) :=
  (markedCheck_sound pe 1 markedBook1 markedCheck1).1

theorem S1_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 1 (markedModel 1 markedBook1) true :=
  (markedCheck_sound pe 1 markedBook1 markedCheck1).2 true

theorem S1_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 1 (markedModel 1 markedBook1) false :=
  (markedCheck_sound pe 1 markedBook1 markedCheck1).2 false

theorem S1_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[0]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[1]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[2]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[3]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[4]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[5]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[6]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[7]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[8]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[9]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[10]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[11]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[12]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[13]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[14]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[15]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[16]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[17]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[18]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[19]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[20]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[21]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[22]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[23]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[24]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[25]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[26]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[27]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[28]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[29]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[30]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[31]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[32]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[33]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[34]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[35]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[36]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[37]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[38]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[39]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[40]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[41]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R42 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[42]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R43 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[43]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R44 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[44]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R45 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[45]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R46 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[46]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R47 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[47]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R48 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[48]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R49 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[49]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_R50 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 1 (rootModel 1 rootBook1) ((s5Grid 1).deduct[50]'(by decide)) :=
  rootCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[0]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[1]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[2]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[3]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[4]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[5]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[6]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[7]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[8]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[9]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[10]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[11]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[12]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

theorem S1_M13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 1 (markedModel 1 markedBook1) ((s5Grid 1).marked[13]'(by decide)) :=
  markedCells1 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
