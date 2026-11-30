import LegendreP2.Proofs.H27b.RootRow3
import LegendreP2.Proofs.H27b.MarkedRow3

/-! S5 ASSEMBLY §2. Named G27 dispatch obligations on the two
shared models. Generated directly from the S5 rows of dispatch.tsv. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem S3_B0 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) :
    S5RootBase 3 (rootModel 3 rootBook3) :=
  rootBasePaid 3 _ (fun _ => rfl) pe rs

theorem S3_RA (pe : LegendreInputs.PrimeEstimates) :
    S5RootMain 3 (rootModel 3 rootBook3) :=
  rootMain3 pe

theorem S3_RE (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 3 (rootModel 3 rootBook3) :=
  rootError3 pe

theorem S3_MA (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedMain 3 (markedModel 3 markedBook3) :=
  (markedCheck_sound pe 3 markedBook3 markedCheck3).1

theorem S3_MEa (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 3 (markedModel 3 markedBook3) true :=
  (markedCheck_sound pe 3 markedBook3 markedCheck3).2 true

theorem S3_MEb (pe : LegendreInputs.PrimeEstimates) :
    S5MarkedError 3 (markedModel 3 markedBook3) false :=
  (markedCheck_sound pe 3 markedBook3 markedCheck3).2 false

theorem S3_R00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[0]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[1]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[2]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[3]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[4]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[5]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[6]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[7]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[8]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[9]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[10]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[11]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[12]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[13]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R14 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[14]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R15 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[15]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R16 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[16]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R17 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[17]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R18 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[18]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R19 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[19]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R20 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[20]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R21 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[21]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R22 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[22]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R23 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[23]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R24 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[24]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R25 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[25]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R26 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[26]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R27 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[27]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R28 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[28]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R29 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[29]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R30 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[30]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R31 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[31]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R32 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[32]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R33 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[33]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R34 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[34]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R35 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[35]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R36 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[36]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R37 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[37]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R38 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[38]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R39 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[39]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R40 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[40]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R41 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[41]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R42 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[42]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R43 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[43]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R44 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[44]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R45 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[45]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R46 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[46]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R47 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[47]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R48 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[48]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R49 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[49]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_R50 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5RootCell 3 (rootModel 3 rootBook3) ((s5Grid 3).deduct[50]'(by decide)) :=
  rootCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M00 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[0]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M01 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[1]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M02 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[2]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M03 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[3]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M04 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[4]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M05 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[5]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M06 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[6]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M07 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[7]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M08 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[8]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M09 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[9]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M10 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[10]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M11 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[11]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M12 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[12]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

theorem S3_M13 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI) :
    S5MarkedCell 3 (markedModel 3 markedBook3) ((s5Grid 3).marked[13]'(by decide)) :=
  markedCells3 pe rs f _ (List.getElem_mem ..)

end LegendreP2.Proofs.H27b
