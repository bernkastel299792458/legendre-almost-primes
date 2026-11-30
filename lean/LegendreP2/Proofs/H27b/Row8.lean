import LegendreP2.Proofs.H27b.TailRow
import LegendreP2.Proofs.H27b.MarkedRow8

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S8_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 8 (rootModel 8 rootBook8) :=
  rootBasePaid 8 _ (fun _ => rfl) pe rs

theorem S8_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 8 (rootModel 8 rootBook8) :=
  rootMain8 pe

theorem S8_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 8 (rootModel 8 rootBook8) :=
  rootError8 pe

theorem S8_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 8 (markedModel 8 markedBook8) :=
  (markedCheck_sound pe 8 markedBook8 markedCheck8).1

theorem S8_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 8 (markedModel 8 markedBook8) true :=
  (markedCheck_sound pe 8 markedBook8 markedCheck8).2 true

theorem S8_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 8 (markedModel 8 markedBook8) false :=
  (markedCheck_sound pe 8 markedBook8 markedCheck8).2 false

theorem S8_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[0]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[1]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[2]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[3]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[4]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[5]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[6]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[7]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[8]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[9]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[10]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[11]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[12]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[13]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[14]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[15]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[16]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[17]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[18]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[19]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[20]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[21]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[22]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[23]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[24]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[25]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[26]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[27]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[28]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[29]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[30]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[31]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[32]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[33]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[34]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[35]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[36]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[37]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[38]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[39]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[40]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 8 (rootModel 8 rootBook8) ((s5Grid 8).deduct[41]'(by decide)) :=
  rootCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[0]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[1]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[2]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[3]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[4]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[5]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[6]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[7]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[8]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[9]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[10]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

theorem S8_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 8 (markedModel 8 markedBook8) ((s5Grid 8).marked[11]'(by decide)) :=
  markedCells8 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
