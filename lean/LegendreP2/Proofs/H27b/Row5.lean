import LegendreP2.Proofs.H27b.RootRow5
import LegendreP2.Proofs.H27b.MarkedRow5

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S5_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 5 (rootModel 5 rootBook5) :=
  rootBasePaid 5 _ (fun _ => rfl) pe rs

theorem S5_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 5 (rootModel 5 rootBook5) :=
  rootMain5 pe

theorem S5_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 5 (rootModel 5 rootBook5) :=
  rootError5 pe

theorem S5_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 5 (markedModel 5 markedBook5) :=
  (markedCheck_sound pe 5 markedBook5 markedCheck5).1

theorem S5_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 5 (markedModel 5 markedBook5) true :=
  (markedCheck_sound pe 5 markedBook5 markedCheck5).2 true

theorem S5_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 5 (markedModel 5 markedBook5) false :=
  (markedCheck_sound pe 5 markedBook5 markedCheck5).2 false

theorem S5_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[0]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[1]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[2]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[3]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[4]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[5]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[6]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[7]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[8]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[9]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[10]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[11]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[12]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[13]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[14]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[15]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[16]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[17]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[18]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[19]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[20]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[21]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[22]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[23]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[24]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[25]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[26]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[27]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[28]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[29]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[30]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[31]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[32]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[33]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[34]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[35]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[36]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[37]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 5 (rootModel 5 rootBook5) ((s5Grid 5).deduct[38]'(by decide)) :=
  rootCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[0]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[1]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[2]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[3]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[4]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[5]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[6]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[7]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[8]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[9]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[10]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

theorem S5_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 5 (markedModel 5 markedBook5) ((s5Grid 5).marked[11]'(by decide)) :=
  markedCells5 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
