import S8.RealRows.Dyadic236Plan
import S8.RealRows.Funded236
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic236Prices000
import S8.RealRows.Dyadic236Prices001
import S8.RealRows.Dyadic236Prices002
import S8.RealRows.Dyadic236Prices003
import S8.RealRows.Dyadic236Prices004
import S8.RealRows.Dyadic236Prices005
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s4_0 := job4.block.steps[0]'(by decide +kernel)
theorem s4_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_0 :=
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K0End3D2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K0End3D2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K0End3D2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K0End3D2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K4End7D2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K4End7D2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K4End7D2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K4End7D2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K8End11D2.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K8End11D2.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K8End11D2.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K8End11D2.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K12End15D2.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K12End15D2.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K12End15D2.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K12End15D2.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K16End19D2.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K16End19D2.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K16End19D2.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K16End19D2.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K20End23D2.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K20End23D2.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K20End23D2.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K20End23D2.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K24End27D2.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K24End27D2.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K24End27D2.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K24End27D2.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K28End31D2.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K28End31D2.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K28End31D2.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K28End31D2.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K32End35D2.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K32End35D2.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K32End35D2.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K32End35D2.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K36End39D2.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K36End39D2.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K36End39D2.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K36End39D2.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K40End43D2.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K40End43D2.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K40End43D2.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K40End43D2.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K44End47D2.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K44End47D2.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K44End47D2.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K44End47D2.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K48End51D2.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K48End51D2.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K48End51D2.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K48End51D2.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K52End55D2.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K52End55D2.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K52End55D2.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K52End55D2.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K56End59D2.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K56End59D2.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K56End59D2.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K56End59D2.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  S8FlexTree.price_substep r job4 _ s4_60 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K60End61D2.paid pe)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  S8FlexTree.price_substep r job4 _ s4_61 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ4K60End61D2.paid pe)
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job4.block.steps, PrimeHeightJob r job4 s := by
  intro s hs
  change s∈[s4_0,s4_1,s4_2,s4_3,s4_4,s4_5,s4_6,s4_7,s4_8,s4_9,s4_10,s4_11,s4_12,s4_13,s4_14,s4_15,s4_16,s4_17,s4_18,s4_19,s4_20,s4_21,s4_22,s4_23,s4_24,s4_25,s4_26,s4_27,s4_28,s4_29,s4_30,s4_31,s4_32,s4_33,s4_34,s4_35,s4_36,s4_37,s4_38,s4_39,s4_40,s4_41,s4_42,s4_43,s4_44,s4_45,s4_46,s4_47,s4_48,s4_49,s4_50,s4_51,s4_52,s4_53,s4_54,s4_55,s4_56,s4_57,s4_58,s4_59,s4_60,s4_61] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4_0_paid pe
  · exact s4_1_paid pe
  · exact s4_2_paid pe
  · exact s4_3_paid pe
  · exact s4_4_paid pe
  · exact s4_5_paid pe
  · exact s4_6_paid pe
  · exact s4_7_paid pe
  · exact s4_8_paid pe
  · exact s4_9_paid pe
  · exact s4_10_paid pe
  · exact s4_11_paid pe
  · exact s4_12_paid pe
  · exact s4_13_paid pe
  · exact s4_14_paid pe
  · exact s4_15_paid pe
  · exact s4_16_paid pe
  · exact s4_17_paid pe
  · exact s4_18_paid pe
  · exact s4_19_paid pe
  · exact s4_20_paid pe
  · exact s4_21_paid pe
  · exact s4_22_paid pe
  · exact s4_23_paid pe
  · exact s4_24_paid pe
  · exact s4_25_paid pe
  · exact s4_26_paid pe
  · exact s4_27_paid pe
  · exact s4_28_paid pe
  · exact s4_29_paid pe
  · exact s4_30_paid pe
  · exact s4_31_paid pe
  · exact s4_32_paid pe
  · exact s4_33_paid pe
  · exact s4_34_paid pe
  · exact s4_35_paid pe
  · exact s4_36_paid pe
  · exact s4_37_paid pe
  · exact s4_38_paid pe
  · exact s4_39_paid pe
  · exact s4_40_paid pe
  · exact s4_41_paid pe
  · exact s4_42_paid pe
  · exact s4_43_paid pe
  · exact s4_44_paid pe
  · exact s4_45_paid pe
  · exact s4_46_paid pe
  · exact s4_47_paid pe
  · exact s4_48_paid pe
  · exact s4_49_paid pe
  · exact s4_50_paid pe
  · exact s4_51_paid pe
  · exact s4_52_paid pe
  · exact s4_53_paid pe
  · exact s4_54_paid pe
  · exact s4_55_paid pe
  · exact s4_56_paid pe
  · exact s4_57_paid pe
  · exact s4_58_paid pe
  · exact s4_59_paid pe
  · exact s4_60_paid pe
  · exact s4_61_paid pe
#print axioms paid4
def s5_0 := job5.block.steps[0]'(by decide +kernel)
theorem s5_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_0 :=
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K0End3D2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K0End3D2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K0End3D2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K0End3D2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K4End7D2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K4End7D2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K4End7D2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K4End7D2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K8End11D2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K8End11D2.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K8End11D2.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K8End11D2.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K12End15D2.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K12End15D2.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K12End15D2.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K12End15D2.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K16End19D2.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K16End19D2.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K16End19D2.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K16End19D2.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K20End23D2.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K20End23D2.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K20End23D2.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K20End23D2.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K24End27D2.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K24End27D2.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K24End27D2.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K24End27D2.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K28End31D2.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K28End31D2.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K28End31D2.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K28End31D2.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K32End35D2.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K32End35D2.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K32End35D2.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K32End35D2.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K36End39D2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K36End39D2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K36End39D2.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K36End39D2.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K40End43D2.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K40End43D2.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  S8FlexTree.price_substep r job5 _ s5_42 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K40End43D2.paid pe)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  S8FlexTree.price_substep r job5 _ s5_43 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ5K40End43D2.paid pe)
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job5.block.steps, PrimeHeightJob r job5 s := by
  intro s hs
  change s∈[s5_0,s5_1,s5_2,s5_3,s5_4,s5_5,s5_6,s5_7,s5_8,s5_9,s5_10,s5_11,s5_12,s5_13,s5_14,s5_15,s5_16,s5_17,s5_18,s5_19,s5_20,s5_21,s5_22,s5_23,s5_24,s5_25,s5_26,s5_27,s5_28,s5_29,s5_30,s5_31,s5_32,s5_33,s5_34,s5_35,s5_36,s5_37,s5_38,s5_39,s5_40,s5_41,s5_42,s5_43] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s5_0_paid pe
  · exact s5_1_paid pe
  · exact s5_2_paid pe
  · exact s5_3_paid pe
  · exact s5_4_paid pe
  · exact s5_5_paid pe
  · exact s5_6_paid pe
  · exact s5_7_paid pe
  · exact s5_8_paid pe
  · exact s5_9_paid pe
  · exact s5_10_paid pe
  · exact s5_11_paid pe
  · exact s5_12_paid pe
  · exact s5_13_paid pe
  · exact s5_14_paid pe
  · exact s5_15_paid pe
  · exact s5_16_paid pe
  · exact s5_17_paid pe
  · exact s5_18_paid pe
  · exact s5_19_paid pe
  · exact s5_20_paid pe
  · exact s5_21_paid pe
  · exact s5_22_paid pe
  · exact s5_23_paid pe
  · exact s5_24_paid pe
  · exact s5_25_paid pe
  · exact s5_26_paid pe
  · exact s5_27_paid pe
  · exact s5_28_paid pe
  · exact s5_29_paid pe
  · exact s5_30_paid pe
  · exact s5_31_paid pe
  · exact s5_32_paid pe
  · exact s5_33_paid pe
  · exact s5_34_paid pe
  · exact s5_35_paid pe
  · exact s5_36_paid pe
  · exact s5_37_paid pe
  · exact s5_38_paid pe
  · exact s5_39_paid pe
  · exact s5_40_paid pe
  · exact s5_41_paid pe
  · exact s5_42_paid pe
  · exact s5_43_paid pe
#print axioms paid5
def s6_0 := job6.block.steps[0]'(by decide +kernel)
/-- plan block 6 (absolute), plan cells all; engine pair fee 0.115018846, Lean charge ≤ 0.115018846. -/
def b006_0 : PairBlock :=
  ⟨.square (230325070166666666666667065333/641660586666666666666667776000) (165839121478260957/500000000000000000) (715010418626103319/1000000000000000000) (500248196220914151/500000000000000000),
   ⟨(29573586821/125000000000), (247481490423/1000000000000), (15625000000003841/15625000000000000), (21/50), (119367/500000), (332827859554602483/250000000000000000), (57380148465839/1000000000000000000), 4, 5293159698546, (163357070001735479/1000000000000000000), 20, [((253283/1000000), (17046068287431691/250000000000000000)), ((282381/1000000), (88467027695353279/500000000000000000)), ((311479/1000000), (55001750542587369/200000000000000000))]⟩,
   (227714460833333333333333725901/962490880000000000000001664000), 700, (115018846459103771/1000000000000000000)⟩

theorem b006_0_check : b006_0.check r 237 = true := by decide +kernel

def b006_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2084321442104707884701/5000000000000000000000), (21/50), (1000000000000245823008037096719/1000000000000000000000000000000), (332998740630837721274899377963/250000000000000000000000000000), (419789720759575033540679/1000000000000000000000000000000)⟩
theorem b006_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((165839121478260957/500000000000000000):ℚ):ℝ)*ℓ + (((715010418626103319/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((230325070166666666666667065333/641660586666666666666667776000):ℚ)*ℓ)) (Real.exp (((227714460833333333333333725901/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (230325070166666666666667065333/641660586666666666666667776000) (227714460833333333333333725901/962490880000000000000001664000) (3068/25) b006_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (230325070166666666666667065333/641660586666666666666667776000) (227714460833333333333333725901/962490880000000000000001664000) (3068/25) b006_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((165839121478260957/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (230325070166666666666667065333/641660586666666666666667776000) (227714460833333333333333725901/962490880000000000000001664000) (3068/25) b006_0_w := by decide +kernel
  have ed : ((715010418626103319/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (230325070166666666666667065333/641660586666666666666667776000) (227714460833333333333333725901/962490880000000000000001664000) (3068/25) b006_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s6_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_0 :=
  LocalHeight.absolute pe context job6 s6_0 b006_0 (230325070166666666666667065333/641660586666666666666667776000) (500248196220914151/500000000000000000) ⟨(165839121478260957/500000000000000000),(715010418626103319/1000000000000000000),(9852587362434743/1000000000000000000),(2963138422377085809/1000000000000000000),(22118818360153/31250000000000000)⟩ ⟨(230325070166666666666667065333/641660586666666666666667776000),0,(2657501225792321/12500000000000000),(1000000),(5)⟩
    b006_0_check rfl (b006_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K0End3D2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K0End3D2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K0End3D2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K4End7D2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K4End7D2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K4End7D2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K4End7D2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K8End11D2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K8End11D2.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K8End11D2.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K8End11D2.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K12End15D2.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K12End15D2.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K12End15D2.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K12End15D2.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K16End19D2.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K16End19D2.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K16End19D2.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K16End19D2.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K20End23D2.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K20End23D2.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K20End23D2.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K20End23D2.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K24End27D2.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K24End27D2.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K24End27D2.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K24End27D2.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K28End31D2.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K28End31D2.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K28End31D2.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K28End31D2.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K32End35D2.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K32End35D2.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K32End35D2.paid pe)
def s6_35 := job6.block.steps[35]'(by decide +kernel)
theorem s6_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_35 :=
  S8FlexTree.price_substep r job6 _ s6_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ6K32End35D2.paid pe)
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job6.block.steps, PrimeHeightJob r job6 s := by
  intro s hs
  change s∈[s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9,s6_10,s6_11,s6_12,s6_13,s6_14,s6_15,s6_16,s6_17,s6_18,s6_19,s6_20,s6_21,s6_22,s6_23,s6_24,s6_25,s6_26,s6_27,s6_28,s6_29,s6_30,s6_31,s6_32,s6_33,s6_34,s6_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s6_0_paid pe
  · exact s6_1_paid pe
  · exact s6_2_paid pe
  · exact s6_3_paid pe
  · exact s6_4_paid pe
  · exact s6_5_paid pe
  · exact s6_6_paid pe
  · exact s6_7_paid pe
  · exact s6_8_paid pe
  · exact s6_9_paid pe
  · exact s6_10_paid pe
  · exact s6_11_paid pe
  · exact s6_12_paid pe
  · exact s6_13_paid pe
  · exact s6_14_paid pe
  · exact s6_15_paid pe
  · exact s6_16_paid pe
  · exact s6_17_paid pe
  · exact s6_18_paid pe
  · exact s6_19_paid pe
  · exact s6_20_paid pe
  · exact s6_21_paid pe
  · exact s6_22_paid pe
  · exact s6_23_paid pe
  · exact s6_24_paid pe
  · exact s6_25_paid pe
  · exact s6_26_paid pe
  · exact s6_27_paid pe
  · exact s6_28_paid pe
  · exact s6_29_paid pe
  · exact s6_30_paid pe
  · exact s6_31_paid pe
  · exact s6_32_paid pe
  · exact s6_33_paid pe
  · exact s6_34_paid pe
  · exact s6_35_paid pe
#print axioms paid6
def s7_0 := job7.block.steps[0]'(by decide +kernel)
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.0879820176, Lean charge ≤ 0.0879820176. -/
def b007_1 : PairBlock :=
  ⟨.square (680490993833333333333334511499/1924981760000000000000003328000) (83370158473429569/250000000000000000) (804259309496009127/1000000000000000000) (500248196220914151/500000000000000000),
   ⟨(123740745211/500000000000), (64593571569/250000000000), (1000000000000064577/1000000000000000000), (21/50), (227841/1000000), (166365608144664237/125000000000000000), (44797285111921/500000000000000000), 4, 1390448565493, (1306856560428567/8000000000000000), 20, [((51933/200000), (48056545658421179/1000000000000000000)), ((4438/15625), (137751114831692807/1000000000000000000)), ((308399/1000000), (220058606103383043/1000000000000000000))]⟩,
   (79399559166666666666666803467/320830293333333333333333888000), 700, (87982017592249769/1000000000000000000)⟩

theorem b007_1_check : b007_1.check r 237 = true := by decide +kernel

def b007_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (713124603927812678063/2000000000000000000000), (21/50), (200000000000012915265423268579/200000000000000000000000000000), (4162480329234287839859197761/3125000000000000000000000000), (6556921904053380267413/12500000000000000000000000000)⟩
theorem b007_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83370158473429569/250000000000000000):ℚ):ℝ)*ℓ + (((804259309496009127/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((680490993833333333333334511499/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((79399559166666666666666803467/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83370158473429569/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_1_w := by decide +kernel
  have ed : ((804259309496009127/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  LocalHeight.absolute pe context job7 s7_0 b007_1 (680490993833333333333334511499/1924981760000000000000003328000) (500248196220914151/500000000000000000) ⟨(83370158473429569/250000000000000000),(804259309496009127/1000000000000000000),(2427459543219987/250000000000000000),(735279857788699947/250000000000000000),(687207151896031/1000000000000000000)⟩ ⟨(680490993833333333333334511499/1924981760000000000000003328000),0,(211054350727842149/1000000000000000000),(1000000),(5)⟩
    b007_1_check rfl (b007_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K0End3D2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K0End3D2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K0End3D2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K4End7D2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K4End7D2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K4End7D2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K4End7D2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K8End11D2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K8End11D2.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K8End11D2.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K8End11D2.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K12End15D2.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K12End15D2.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K12End15D2.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K12End15D2.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K16End19D2.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K16End19D2.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K16End19D2.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K16End19D2.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K20End23D2.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K20End23D2.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K20End23D2.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K20End23D2.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K24End27D2.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K24End27D2.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K24End27D2.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K24End27D2.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K28End31D2.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K28End31D2.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K28End31D2.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K28End31D2.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K32End35D2.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K32End35D2.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K32End35D2.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ7K32End35D2.paid pe)
def s7_36 := job7.block.steps[36]'(by decide +kernel)
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.0832350488, Lean charge ≤ 0.0832350488. -/
def b007_2 : PairBlock :=
  ⟨.square (676789105833333333333334505099/1924981760000000000000003328000) (332238042232643681/1000000000000000000) (16246640209830291/20000000000000000) (500248196220914151/500000000000000000),
   ⟨(123740745211/500000000000), (64593571569/250000000000), (1000000000000064577/1000000000000000000), (21/50), (227841/1000000), (166365608144664237/125000000000000000), (44797285111921/500000000000000000), 4, 1390448565493, (1306856560428567/8000000000000000), 20, [((51933/200000), (48056545658421179/1000000000000000000)), ((4438/15625), (137751114831692807/1000000000000000000)), ((308399/1000000), (220058606103383043/1000000000000000000))]⟩,
   (79399559166666666666666803467/320830293333333333333333888000), 700, (20808762189552337/250000000000000000)⟩

theorem b007_2_check : b007_2.check r 237 = true := by decide +kernel

def b007_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3511074261718704280109/10000000000000000000000), (21/50), (200000000000012915265423268579/200000000000000000000000000000), (66599659508913193092997074969/50000000000000000000000000000), (113497028935635667641677/200000000000000000000000000000)⟩
theorem b007_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332238042232643681/1000000000000000000):ℚ):ℝ)*ℓ + (((16246640209830291/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((676789105833333333333334505099/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((79399559166666666666666803467/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (676789105833333333333334505099/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (676789105833333333333334505099/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332238042232643681/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (676789105833333333333334505099/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_2_w := by decide +kernel
  have ed : ((16246640209830291/20000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (676789105833333333333334505099/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (3068/25) b007_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_36 :=
  LocalHeight.absolute pe context job7 s7_36 b007_2 (676789105833333333333334505099/1924981760000000000000003328000) (500248196220914151/500000000000000000) ⟨(332238042232643681/1000000000000000000),(16246640209830291/20000000000000000),(5449584387534959/100000000000000000),(92229275888900439/31250000000000000),(970935423807479/250000000000000000)⟩ ⟨(676789105833333333333334505099/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
    b007_2_check rfl (b007_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job7.block.steps, PrimeHeightJob r job7 s := by
  intro s hs
  change s∈[s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6,s7_7,s7_8,s7_9,s7_10,s7_11,s7_12,s7_13,s7_14,s7_15,s7_16,s7_17,s7_18,s7_19,s7_20,s7_21,s7_22,s7_23,s7_24,s7_25,s7_26,s7_27,s7_28,s7_29,s7_30,s7_31,s7_32,s7_33,s7_34,s7_35,s7_36] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s7_0_paid pe
  · exact s7_1_paid pe
  · exact s7_2_paid pe
  · exact s7_3_paid pe
  · exact s7_4_paid pe
  · exact s7_5_paid pe
  · exact s7_6_paid pe
  · exact s7_7_paid pe
  · exact s7_8_paid pe
  · exact s7_9_paid pe
  · exact s7_10_paid pe
  · exact s7_11_paid pe
  · exact s7_12_paid pe
  · exact s7_13_paid pe
  · exact s7_14_paid pe
  · exact s7_15_paid pe
  · exact s7_16_paid pe
  · exact s7_17_paid pe
  · exact s7_18_paid pe
  · exact s7_19_paid pe
  · exact s7_20_paid pe
  · exact s7_21_paid pe
  · exact s7_22_paid pe
  · exact s7_23_paid pe
  · exact s7_24_paid pe
  · exact s7_25_paid pe
  · exact s7_26_paid pe
  · exact s7_27_paid pe
  · exact s7_28_paid pe
  · exact s7_29_paid pe
  · exact s7_30_paid pe
  · exact s7_31_paid pe
  · exact s7_32_paid pe
  · exact s7_33_paid pe
  · exact s7_34_paid pe
  · exact s7_35_paid pe
  · exact s7_36_paid pe
#print axioms paid7
end
end ClosedCusp.Dyadic236.Exec
