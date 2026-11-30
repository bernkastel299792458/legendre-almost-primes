import LegendreP2.Proofs.H27b.RootRow0
import LegendreP2.Proofs.H27b.MarkedRow0

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S0_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 0 (rootModel 0 rootBook0) :=
  rootBasePaid 0 _ (fun _ => rfl) pe rs

theorem S0_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 0 (rootModel 0 rootBook0) :=
  rootMain0 pe

theorem S0_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 0 (rootModel 0 rootBook0) :=
  rootError0 pe

theorem S0_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 0 (markedModel 0 markedBook0) :=
  (markedCheck_sound pe 0 markedBook0 markedCheck0).1

theorem S0_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 0 (markedModel 0 markedBook0) true :=
  (markedCheck_sound pe 0 markedBook0 markedCheck0).2 true

theorem S0_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 0 (markedModel 0 markedBook0) false :=
  (markedCheck_sound pe 0 markedBook0 markedCheck0).2 false

theorem S0_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[0]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[1]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[2]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[3]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[4]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[5]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[6]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[7]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[8]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[9]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[10]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[11]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[12]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[13]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[14]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[15]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[16]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[17]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[18]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[19]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[20]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[21]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[22]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[23]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[24]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[25]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[26]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[27]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[28]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[29]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[30]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[31]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[32]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[33]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[34]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[35]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[36]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[37]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[38]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[39]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[40]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[41]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R42 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[42]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R43 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[43]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R44 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[44]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R45 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[45]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R46 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[46]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R47 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[47]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R48 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[48]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R49 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[49]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_R50 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 0 (rootModel 0 rootBook0) ((s5Grid 0).deduct[50]'(by decide)) :=
  rootCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[0]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[1]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[2]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[3]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[4]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[5]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[6]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[7]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[8]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[9]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[10]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[11]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[12]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

theorem S0_M13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 0 (markedModel 0 markedBook0) ((s5Grid 0).marked[13]'(by decide)) :=
  markedCells0 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
