import LegendreP2.Proofs.H27b.RootRow6
import LegendreP2.Proofs.H27b.MarkedRow6

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S6_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 6 (rootModel 6 rootBook6) :=
  rootBasePaid 6 _ (fun _ => rfl) pe rs

theorem S6_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 6 (rootModel 6 rootBook6) :=
  rootMain6 pe

theorem S6_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 6 (rootModel 6 rootBook6) :=
  rootError6 pe

theorem S6_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 6 (markedModel 6 markedBook6) :=
  (markedCheck_sound pe 6 markedBook6 markedCheck6).1

theorem S6_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 6 (markedModel 6 markedBook6) true :=
  (markedCheck_sound pe 6 markedBook6 markedCheck6).2 true

theorem S6_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 6 (markedModel 6 markedBook6) false :=
  (markedCheck_sound pe 6 markedBook6 markedCheck6).2 false

theorem S6_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[0]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[1]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[2]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[3]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[4]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[5]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[6]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[7]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[8]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[9]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[10]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[11]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[12]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[13]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[14]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[15]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[16]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[17]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[18]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[19]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[20]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[21]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[22]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[23]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[24]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[25]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[26]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[27]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[28]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[29]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[30]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[31]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[32]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[33]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[34]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[35]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[36]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[37]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 6 (rootModel 6 rootBook6) ((s5Grid 6).deduct[38]'(by decide)) :=
  rootCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[0]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[1]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[2]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[3]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[4]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[5]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[6]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[7]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[8]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[9]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[10]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

theorem S6_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 6 (markedModel 6 markedBook6) ((s5Grid 6).marked[11]'(by decide)) :=
  markedCells6 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
