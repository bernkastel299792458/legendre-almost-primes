import S8.RealRows.Dyadic240Plan
import S8.RealRows.Funded240
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic240Prices002
import S8.RealRows.ActualCoupon240J10K16End19MixedD2
import S8.RealRows.ActualCoupon240J10K36End39MixedD2
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s10_0 := job10.block.steps[0]'(by decide +kernel)
theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  S8FlexTree.price_substep r job10 _ s10_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K0End3D2.paid pe)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K8End11D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K8End11D2.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K8End11D2.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K8End11D2.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  S8FlexTree.price_substep r job10 _ s10_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K12End15D2.paid pe)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  S8FlexTree.price_substep r job10 _ s10_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K12End15D2.paid pe)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  S8FlexTree.price_substep r job10 _ s10_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K12End15D2.paid pe)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  S8FlexTree.price_substep r job10 _ s10_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K12End15D2.paid pe)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  S8FlexTree.price_substep r job10 _ s10_16 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K16End19MixedD2.paid pe)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  S8FlexTree.price_substep r job10 _ s10_17 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K16End19MixedD2.paid pe)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  S8FlexTree.price_substep r job10 _ s10_18 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K16End19MixedD2.paid pe)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  S8FlexTree.price_substep r job10 _ s10_19 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K16End19MixedD2.paid pe)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  S8FlexTree.price_substep r job10 _ s10_20 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K20End23D2.paid pe)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  S8FlexTree.price_substep r job10 _ s10_21 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K20End23D2.paid pe)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  S8FlexTree.price_substep r job10 _ s10_22 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K20End23D2.paid pe)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  S8FlexTree.price_substep r job10 _ s10_23 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K20End23D2.paid pe)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  S8FlexTree.price_substep r job10 _ s10_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K24End27D2.paid pe)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  S8FlexTree.price_substep r job10 _ s10_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K24End27D2.paid pe)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  S8FlexTree.price_substep r job10 _ s10_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K24End27D2.paid pe)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  S8FlexTree.price_substep r job10 _ s10_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K24End27D2.paid pe)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  S8FlexTree.price_substep r job10 _ s10_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K28End31D2.paid pe)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  S8FlexTree.price_substep r job10 _ s10_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K28End31D2.paid pe)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  S8FlexTree.price_substep r job10 _ s10_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K28End31D2.paid pe)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  S8FlexTree.price_substep r job10 _ s10_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K28End31D2.paid pe)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  S8FlexTree.price_substep r job10 _ s10_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K32End35D2.paid pe)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  S8FlexTree.price_substep r job10 _ s10_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K32End35D2.paid pe)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  S8FlexTree.price_substep r job10 _ s10_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K32End35D2.paid pe)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  S8FlexTree.price_substep r job10 _ s10_35 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K32End35D2.paid pe)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  S8FlexTree.price_substep r job10 _ s10_36 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K36End39MixedD2.paid pe)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  S8FlexTree.price_substep r job10 _ s10_37 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K36End39MixedD2.paid pe)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  S8FlexTree.price_substep r job10 _ s10_38 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K36End39MixedD2.paid pe)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  S8FlexTree.price_substep r job10 _ s10_39 context.adm context.deg (by decide +kernel) (ActualCoupon240J10K36End39MixedD2.paid pe)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  S8FlexTree.price_substep r job10 _ s10_40 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K40End43D2.paid pe)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  S8FlexTree.price_substep r job10 _ s10_41 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K40End43D2.paid pe)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  S8FlexTree.price_substep r job10 _ s10_42 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K40End43D2.paid pe)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  S8FlexTree.price_substep r job10 _ s10_43 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K40End43D2.paid pe)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  S8FlexTree.price_substep r job10 _ s10_44 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K44End47D2.paid pe)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  S8FlexTree.price_substep r job10 _ s10_45 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K44End47D2.paid pe)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  S8FlexTree.price_substep r job10 _ s10_46 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K44End47D2.paid pe)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  S8FlexTree.price_substep r job10 _ s10_47 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K44End47D2.paid pe)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  S8FlexTree.price_substep r job10 _ s10_48 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K48End51D2.paid pe)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  S8FlexTree.price_substep r job10 _ s10_49 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K48End51D2.paid pe)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  S8FlexTree.price_substep r job10 _ s10_50 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K48End51D2.paid pe)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  S8FlexTree.price_substep r job10 _ s10_51 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K48End51D2.paid pe)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  S8FlexTree.price_substep r job10 _ s10_52 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K52End53D2.paid pe)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  S8FlexTree.price_substep r job10 _ s10_53 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ10K52End53D2.paid pe)
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job10.block.steps, PrimeHeightJob r job10 s := by
  intro s hs
  change s∈[s10_0,s10_1,s10_2,s10_3,s10_4,s10_5,s10_6,s10_7,s10_8,s10_9,s10_10,s10_11,s10_12,s10_13,s10_14,s10_15,s10_16,s10_17,s10_18,s10_19,s10_20,s10_21,s10_22,s10_23,s10_24,s10_25,s10_26,s10_27,s10_28,s10_29,s10_30,s10_31,s10_32,s10_33,s10_34,s10_35,s10_36,s10_37,s10_38,s10_39,s10_40,s10_41,s10_42,s10_43,s10_44,s10_45,s10_46,s10_47,s10_48,s10_49,s10_50,s10_51,s10_52,s10_53] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s10_0_paid pe
  · exact s10_1_paid pe
  · exact s10_2_paid pe
  · exact s10_3_paid pe
  · exact s10_4_paid pe
  · exact s10_5_paid pe
  · exact s10_6_paid pe
  · exact s10_7_paid pe
  · exact s10_8_paid pe
  · exact s10_9_paid pe
  · exact s10_10_paid pe
  · exact s10_11_paid pe
  · exact s10_12_paid pe
  · exact s10_13_paid pe
  · exact s10_14_paid pe
  · exact s10_15_paid pe
  · exact s10_16_paid pe
  · exact s10_17_paid pe
  · exact s10_18_paid pe
  · exact s10_19_paid pe
  · exact s10_20_paid pe
  · exact s10_21_paid pe
  · exact s10_22_paid pe
  · exact s10_23_paid pe
  · exact s10_24_paid pe
  · exact s10_25_paid pe
  · exact s10_26_paid pe
  · exact s10_27_paid pe
  · exact s10_28_paid pe
  · exact s10_29_paid pe
  · exact s10_30_paid pe
  · exact s10_31_paid pe
  · exact s10_32_paid pe
  · exact s10_33_paid pe
  · exact s10_34_paid pe
  · exact s10_35_paid pe
  · exact s10_36_paid pe
  · exact s10_37_paid pe
  · exact s10_38_paid pe
  · exact s10_39_paid pe
  · exact s10_40_paid pe
  · exact s10_41_paid pe
  · exact s10_42_paid pe
  · exact s10_43_paid pe
  · exact s10_44_paid pe
  · exact s10_45_paid pe
  · exact s10_46_paid pe
  · exact s10_47_paid pe
  · exact s10_48_paid pe
  · exact s10_49_paid pe
  · exact s10_50_paid pe
  · exact s10_51_paid pe
  · exact s10_52_paid pe
  · exact s10_53_paid pe
#print axioms paid10
def s11_0 := job11.block.steps[0]'(by decide +kernel)
theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K0End3D2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0162748625, Lean charge ≤ 0.0162748625. -/
def b011_0 : PairBlock :=
  ⟨.square (20669/62400) (65965979408516593/200000000000000000) (298398110786121473/250000000000000000) (100043630728189131/100000000000000000),
   ⟨(150833333333/500000000000), (302916666667/1000000000000), (200000000000000009/200000000000000000), (21/50), (178477/1000000), (165605439562744239/125000000000000000), (298186812418587/500000000000000000), 4, 4714598520, (163357090717369669/1000000000000000000), 20, [((150833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (181/600), 700, (4068715616367477/250000000000000000)⟩

theorem b011_0_check : b011_0.check r 244 = true := by decide +kernel

def b011_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (467511709023224023211/5000000000000000000000), (21/50), (500000000000000022317798370491/500000000000000000000000000000), (332996889481248835103765478747/250000000000000000000000000000), (1036839583721632078173751/1000000000000000000000000000000)⟩
theorem b011_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((65965979408516593/200000000000000000):ℚ):ℝ)*ℓ + (((298398110786121473/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20669/62400):ℚ)*ℓ)) (Real.exp (((181/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20669/62400) (181/600) (624/5) b011_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20669/62400) (181/600) (624/5) b011_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((65965979408516593/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20669/62400) (181/600) (624/5) b011_0_w := by decide +kernel
  have ed : ((298398110786121473/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20669/62400) (181/600) (624/5) b011_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_0 (20669/62400) (100043630728189131/100000000000000000) ⟨(65965979408516593/200000000000000000),(298398110786121473/250000000000000000),(55514482113745833/500000000000000000),(736947586396688781/250000000000000000),(30672710641779/3906250000000000)⟩ ⟨(20669/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_0_check rfl (b011_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_0 (20669/62400) (100043630728189131/100000000000000000) ⟨(65965979408516593/200000000000000000),(298398110786121473/250000000000000000),(58528311379056529/500000000000000000),(736947586396688781/250000000000000000),(8278503267570447/1000000000000000000)⟩ ⟨(20669/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_0_check rfl (b011_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_0 (20669/62400) (100043630728189131/100000000000000000) ⟨(65965979408516593/200000000000000000),(298398110786121473/250000000000000000),(130111412969055779/1000000000000000000),(736947586396688781/250000000000000000),(9201766905904361/1000000000000000000)⟩ ⟨(20669/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_0_check rfl (b011_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_0 (20669/62400) (100043630728189131/100000000000000000) ⟨(65965979408516593/200000000000000000),(298398110786121473/250000000000000000),(72311072137227061/500000000000000000),(736947586396688781/250000000000000000),(5113998959346077/500000000000000000)⟩ ⟨(20669/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_0_check rfl (b011_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0153416993, Lean charge ≤ 0.0153416993. -/
def b011_1 : PairBlock :=
  ⟨.square (2063/6240) (329379859688522413/1000000000000000000) (1202507410939132503/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (1000000000000000039/1000000000000000000), (21/50), (177227/1000000), (66223076694073053/50000000000000000), (125641101975649/200000000000000000), 4, 4033618093, (20419636777228683/125000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (3068339862986917/200000000000000000)⟩

theorem b011_1_check : b011_1.check r 244 = true := by decide +kernel

def b011_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (500000000000000019094197504721/500000000000000000000000000000), (41624600943404335624218347889/31250000000000000000000000000), (133018865221458593884037/125000000000000000000000000000)⟩
theorem b011_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379859688522413/1000000000000000000):ℚ):ℝ)*ℓ + (((1202507410939132503/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (624/5) b011_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (624/5) b011_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379859688522413/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (624/5) b011_1_w := by decide +kernel
  have ed : ((1202507410939132503/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (624/5) b011_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_1 (2063/6240) (100043630728189131/100000000000000000) ⟨(329379859688522413/1000000000000000000),(1202507410939132503/1000000000000000000),(55514482113745833/500000000000000000),(1475547040641382223/500000000000000000),(3934881002550487/500000000000000000)⟩ ⟨(2063/6240),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_1_check rfl (b011_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_1 (2063/6240) (100043630728189131/100000000000000000) ⟨(329379859688522413/1000000000000000000),(1202507410939132503/1000000000000000000),(58528311379056529/500000000000000000),(1475547040641382223/500000000000000000),(4148502008627843/500000000000000000)⟩ ⟨(2063/6240),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_1_check rfl (b011_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_1 (2063/6240) (100043630728189131/100000000000000000) ⟨(329379859688522413/1000000000000000000),(1202507410939132503/1000000000000000000),(130111412969055779/1000000000000000000),(1475547040641382223/500000000000000000),(9222330959657283/1000000000000000000)⟩ ⟨(2063/6240),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_1_check rfl (b011_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_1 (2063/6240) (100043630728189131/100000000000000000) ⟨(329379859688522413/1000000000000000000),(1202507410939132503/1000000000000000000),(72311072137227061/500000000000000000),(1475547040641382223/500000000000000000),(10250855387386541/1000000000000000000)⟩ ⟨(2063/6240),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_1_check rfl (b011_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0144333534, Lean charge ≤ 0.0144333534. -/
def b011_2 : PairBlock :=
  ⟨.square (20591/62400) (328917852395729629/1000000000000000000) (1211402454751945247/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (1000000000000000033/1000000000000000000), (21/50), (175977/1000000), (331014790663743051/250000000000000000), (661736445418983/1000000000000000000), 4, 3450999030, (163357098309258627/1000000000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (1804169174115117/125000000000000000)⟩

theorem b011_2_check : b011_2.check r 244 = true := by decide +kernel

def b011_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (1000000000000000032672432315847/1000000000000000000000000000000), (66599344691000177986680553011/50000000000000000000000000000), (218436333274004439815663/200000000000000000000000000000)⟩
theorem b011_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328917852395729629/1000000000000000000):ℚ):ℝ)*ℓ + (((1211402454751945247/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (624/5) b011_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (624/5) b011_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328917852395729629/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (624/5) b011_2_w := by decide +kernel
  have ed : ((1211402454751945247/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (624/5) b011_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_2 (20591/62400) (100043630728189131/100000000000000000) ⟨(328917852395729629/1000000000000000000),(1211402454751945247/1000000000000000000),(55514482113745833/500000000000000000),(738627771193775091/250000000000000000),(1971983509978629/250000000000000000)⟩ ⟨(20591/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_2_check rfl (b011_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_2 (20591/62400) (100043630728189131/100000000000000000) ⟨(328917852395729629/1000000000000000000),(1211402454751945247/1000000000000000000),(58528311379056529/500000000000000000),(738627771193775091/250000000000000000),(8316162594827909/1000000000000000000)⟩ ⟨(20591/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_2_check rfl (b011_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_2 (20591/62400) (100043630728189131/100000000000000000) ⟨(328917852395729629/1000000000000000000),(1211402454751945247/1000000000000000000),(130111412969055779/1000000000000000000),(738627771193775091/250000000000000000),(9243626205835283/1000000000000000000)⟩ ⟨(20591/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_2_check rfl (b011_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_2 (20591/62400) (100043630728189131/100000000000000000) ⟨(328917852395729629/1000000000000000000),(1211402454751945247/1000000000000000000),(72311072137227061/500000000000000000),(738627771193775091/250000000000000000),(10274525595055773/1000000000000000000)⟩ ⟨(20591/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_2_check rfl (b011_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0135593419, Lean charge ≤ 0.0135593419. -/
def b011_3 : PairBlock :=
  ⟨.square (2569/7800) (10263873464609649/31250000000000000) (305069450294052953/250000000000000000) (100043630728189131/100000000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (250000000000000007/250000000000000000), (21/50), (174727/1000000), (2585225223760749/1953125000000000), (5445758746417/7812500000000000), 4, 2952533936, (32671420618285657/200000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (847458866409883/62500000000000000)⟩

theorem b011_3_check : b011_3.check r 244 = true := by decide +kernel

def b011_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (500000000000000013976599869799/500000000000000000000000000000), (332996637147697897460726372019/250000000000000000000000000000), (1120950767367513091209327/1000000000000000000000000000000)⟩
theorem b011_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((10263873464609649/31250000000000000):ℚ):ℝ)*ℓ + (((305069450294052953/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (624/5) b011_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (624/5) b011_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((10263873464609649/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (624/5) b011_3_w := by decide +kernel
  have ed : ((305069450294052953/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (624/5) b011_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_3 (2569/7800) (100043630728189131/100000000000000000) ⟨(10263873464609649/31250000000000000),(305069450294052953/250000000000000000),(55514482113745833/500000000000000000),(1479020719839147219/500000000000000000),(3953366274893501/500000000000000000)⟩ ⟨(2569/7800),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_3 (2569/7800) (100043630728189131/100000000000000000) ⟨(10263873464609649/31250000000000000),(305069450294052953/250000000000000000),(58528311379056529/500000000000000000),(1479020719839147219/500000000000000000),(4167990829101783/500000000000000000)⟩ ⟨(2569/7800),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_3 (2569/7800) (100043630728189131/100000000000000000) ⟨(10263873464609649/31250000000000000),(305069450294052953/250000000000000000),(130111412969055779/1000000000000000000),(1479020719839147219/500000000000000000),(1853131119756017/200000000000000000)⟩ ⟨(2569/7800),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_3 (2569/7800) (100043630728189131/100000000000000000) ⟨(10263873464609649/31250000000000000),(305069450294052953/250000000000000000),(72311072137227061/500000000000000000),(1479020719839147219/500000000000000000),(2059802365105161/200000000000000000)⟩ ⟨(2569/7800),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0127143606, Lean charge ≤ 0.0127143606. -/
def b011_4 : PairBlock :=
  ⟨.square (20513/62400) (327958229886616217/1000000000000000000) (614566837189704597/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (125000000000000003/125000000000000000), (21/50), (173477/1000000), (82699302704346657/62500000000000000), (183565765217781/250000000000000000), 4, 2526067543, (81678554340476779/500000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (794647539923649/62500000000000000)⟩

theorem b011_4_check : b011_4.check r 244 = true := by decide +kernel

def b011_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (100000000000000002391561693749/100000000000000000000000000000), (166498274283489341990785289703/125000000000000000000000000000), (575238836886003071570099/500000000000000000000000000000)⟩
theorem b011_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327958229886616217/1000000000000000000):ℚ):ℝ)*ℓ + (((614566837189704597/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (624/5) b011_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (624/5) b011_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327958229886616217/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (624/5) b011_4_w := by decide +kernel
  have ed : ((614566837189704597/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (624/5) b011_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_4 (20513/62400) (100043630728189131/100000000000000000) ⟨(327958229886616217/1000000000000000000),(614566837189704597/500000000000000000),(55514482113745833/500000000000000000),(2961685259325424467/1000000000000000000),(3963080143131009/500000000000000000)⟩ ⟨(20513/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_4 (20513/62400) (100043630728189131/100000000000000000) ⟨(327958229886616217/1000000000000000000),(614566837189704597/500000000000000000),(58528311379056529/500000000000000000),(2961685259325424467/1000000000000000000),(8356464108304969/1000000000000000000)⟩ ⟨(20513/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_4 (20513/62400) (100043630728189131/100000000000000000) ⟨(327958229886616217/1000000000000000000),(614566837189704597/500000000000000000),(130111412969055779/1000000000000000000),(2961685259325424467/1000000000000000000),(2322105590735153/250000000000000000)⟩ ⟨(20513/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_4 (20513/62400) (100043630728189131/100000000000000000) ⟨(327958229886616217/1000000000000000000),(614566837189704597/500000000000000000),(72311072137227061/500000000000000000),(2961685259325424467/1000000000000000000),(10324317662853613/1000000000000000000)⟩ ⟨(20513/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0118970414, Lean charge ≤ 0.0118970414. -/
def b011_5 : PairBlock :=
  ⟨.square (10237/31200) (32746076332967809/100000000000000000) (618985148072520311/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (1000000000000000021/1000000000000000000), (21/50), (172227/1000000), (41334954413645529/31250000000000000), (96681862118157/125000000000000000), 4, 2161200302, (6534284608565489/40000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (5948520718603529/500000000000000000)⟩

theorem b011_5_check : b011_5.check r 244 = true := by decide +kernel

def b011_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (500000000000000010230612932131/500000000000000000000000000000), (66599291530591861991943244911/50000000000000000000000000000), (236156469379336018918363/200000000000000000000000000000)⟩
theorem b011_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((32746076332967809/100000000000000000):ℚ):ℝ)*ℓ + (((618985148072520311/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (624/5) b011_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (624/5) b011_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((32746076332967809/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (624/5) b011_5_w := by decide +kernel
  have ed : ((618985148072520311/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (624/5) b011_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_5 (10237/31200) (100043630728189131/100000000000000000) ⟨(32746076332967809/100000000000000000),(618985148072520311/500000000000000000),(55514482113745833/500000000000000000),(593088537329702067/200000000000000000),(7946220231895281/1000000000000000000)⟩ ⟨(10237/31200),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_5 (10237/31200) (100043630728189131/100000000000000000) ⟨(32746076332967809/100000000000000000),(618985148072520311/500000000000000000),(58528311379056529/500000000000000000),(593088537329702067/200000000000000000),(8377613089607991/1000000000000000000)⟩ ⟨(10237/31200),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_5 (10237/31200) (100043630728189131/100000000000000000) ⟨(32746076332967809/100000000000000000),(618985148072520311/500000000000000000),(130111412969055779/1000000000000000000),(593088537329702067/200000000000000000),(58199562459261/6250000000000000)⟩ ⟨(10237/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_5 (10237/31200) (100043630728189131/100000000000000000) ⟨(32746076332967809/100000000000000000),(618985148072520311/500000000000000000),(72311072137227061/500000000000000000),(593088537329702067/200000000000000000),(10350446992003863/1000000000000000000)⟩ ⟨(10237/31200),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0111144001, Lean charge ≤ 0.0111144001. -/
def b011_6 : PairBlock :=
  ⟨.square (4087/12480) (81737906045343777/250000000000000000) (1246787885913897653/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(154583333333/500000000000), (310416666667/1000000000000), (500000000000000009/500000000000000000), (21/50), (170977/1000000), (330555784120889079/250000000000000000), (814738626370307/1000000000000000000), 4, 1849034781, (163357122850293583/1000000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (11114400075120317/1000000000000000000)⟩

theorem b011_6_check : b011_6.check r 244 = true := by decide +kernel

def b011_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (287793074047575944423/5000000000000000000000), (21/50), (1000000000000000017505789834427/1000000000000000000000000000000), (33299636434417843609323387279/25000000000000000000000000000), (121188527385463558870907/100000000000000000000000000000)⟩
theorem b011_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81737906045343777/250000000000000000):ℚ):ℝ)*ℓ + (((1246787885913897653/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4087/12480):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (4087/12480) (371/1200) (624/5) b011_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (4087/12480) (371/1200) (624/5) b011_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81737906045343777/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (4087/12480) (371/1200) (624/5) b011_6_w := by decide +kernel
  have ed : ((1246787885913897653/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (4087/12480) (371/1200) (624/5) b011_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_6 (4087/12480) (100043630728189131/100000000000000000) ⟨(81737906045343777/250000000000000000),(1246787885913897653/1000000000000000000),(55514482113745833/500000000000000000),(1484656947039532843/500000000000000000),(3983457800484327/500000000000000000)⟩ ⟨(4087/12480),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_6 (4087/12480) (100043630728189131/100000000000000000) ⟨(81737906045343777/250000000000000000),(1246787885913897653/1000000000000000000),(58528311379056529/500000000000000000),(1484656947039532843/500000000000000000),(8399431990894849/1000000000000000000)⟩ ⟨(4087/12480),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_6 (4087/12480) (100043630728189131/100000000000000000) ⟨(81737906045343777/250000000000000000),(1246787885913897653/1000000000000000000),(130111412969055779/1000000000000000000),(1484656947039532843/500000000000000000),(4668091128560571/500000000000000000)⟩ ⟨(4087/12480),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_6 (4087/12480) (100043630728189131/100000000000000000) ⟨(81737906045343777/250000000000000000),(1246787885913897653/1000000000000000000),(72311072137227061/500000000000000000),(1484656947039532843/500000000000000000),(1297175499972371/125000000000000000)⟩ ⟨(4087/12480),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0103555221, Lean charge ≤ 0.0103555221. -/
def b011_7 : PairBlock :=
  ⟨.square (5099/15600) (40803860568536141/125000000000000000) (1255586660824260987/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(155208333333/500000000000), (311666666667/1000000000000), (200000000000000003/200000000000000000), (21/50), (169727/1000000), (330425322283478577/250000000000000000), (858225905507141/1000000000000000000), 4, 1581958700, (10209820735977087/62500000000000000), 20, [((155208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (149/480), 700, (2588880513134657/250000000000000000)⟩

theorem b011_7_check : b011_7.check r 244 = true := by decide +kernel

def b011_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (516133257740377729467/10000000000000000000000), (21/50), (1000000000000000014977239377547/1000000000000000000000000000000), (332996268577555773108533223501/250000000000000000000000000000), (1243807481408963822258833/1000000000000000000000000000000)⟩
theorem b011_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((40803860568536141/125000000000000000):ℚ):ℝ)*ℓ + (((1255586660824260987/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5099/15600):ℚ)*ℓ)) (Real.exp (((149/480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5099/15600) (149/480) (624/5) b011_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5099/15600) (149/480) (624/5) b011_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((40803860568536141/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5099/15600) (149/480) (624/5) b011_7_w := by decide +kernel
  have ed : ((1255586660824260987/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5099/15600) (149/480) (624/5) b011_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_7 (5099/15600) (100043630728189131/100000000000000000) ⟨(40803860568536141/125000000000000000),(1255586660824260987/1000000000000000000),(55514482113745833/500000000000000000),(1486649541734785281/500000000000000000),(3994124920201777/500000000000000000)⟩ ⟨(5099/15600),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_7 (5099/15600) (100043630728189131/100000000000000000) ⟨(40803860568536141/125000000000000000),(1255586660824260987/1000000000000000000),(58528311379056529/500000000000000000),(1486649541734785281/500000000000000000),(8421924446217097/1000000000000000000)⟩ ⟨(5099/15600),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_7 (5099/15600) (100043630728189131/100000000000000000) ⟨(40803860568536141/125000000000000000),(1255586660824260987/1000000000000000000),(130111412969055779/1000000000000000000),(1486649541734785281/500000000000000000),(374447327727979/40000000000000000)⟩ ⟨(5099/15600),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_7 (5099/15600) (100043630728189131/100000000000000000) ⟨(40803860568536141/125000000000000000),(1255586660824260987/1000000000000000000),(72311072137227061/500000000000000000),(1486649541734785281/500000000000000000),(5202596588004429/500000000000000000)⟩ ⟨(5099/15600),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0096299388, Lean charge ≤ 0.0096299388. -/
def b011_8 : PairBlock :=
  ⟨.square (20357/62400) (325898615672554369/1000000000000000000) (632183417875837337/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(155833333333/500000000000), (312916666667/1000000000000), (1000000000000000013/1000000000000000000), (21/50), (168477/1000000), (33028789694862663/25000000000000000), (90403435045779/100000000000000000), 4, 1353459304, (10209821387987791/62500000000000000), 20, [((155833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (187/600), 700, (9629938801142433/1000000000000000000)⟩

theorem b011_8_check : b011_8.check r 244 = true := by decide +kernel

def b011_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (456805960710923020337/10000000000000000000000), (21/50), (125000000000000001601739349481/125000000000000000000000000000), (166498085144174718541289255343/125000000000000000000000000000), (638285275093819570248219/500000000000000000000000000000)⟩
theorem b011_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325898615672554369/1000000000000000000):ℚ):ℝ)*ℓ + (((632183417875837337/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20357/62400):ℚ)*ℓ)) (Real.exp (((187/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20357/62400) (187/600) (624/5) b011_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20357/62400) (187/600) (624/5) b011_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325898615672554369/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20357/62400) (187/600) (624/5) b011_8_w := by decide +kernel
  have ed : ((632183417875837337/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20357/62400) (187/600) (624/5) b011_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_8 (20357/62400) (100043630728189131/100000000000000000) ⟨(325898615672554369/1000000000000000000),(632183417875837337/500000000000000000),(55514482113745833/500000000000000000),(372174810754299263/125000000000000000),(8010226630866767/1000000000000000000)⟩ ⟨(20357/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_8 (20357/62400) (100043630728189131/100000000000000000) ⟨(325898615672554369/1000000000000000000),(632183417875837337/500000000000000000),(58528311379056529/500000000000000000),(372174810754299263/125000000000000000),(2111273584015369/250000000000000000)⟩ ⟨(20357/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_8 (20357/62400) (100043630728189131/100000000000000000) ⟨(325898615672554369/1000000000000000000),(632183417875837337/500000000000000000),(130111412969055779/1000000000000000000),(372174810754299263/125000000000000000),(2346734278744113/250000000000000000)⟩ ⟨(20357/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_8 (20357/62400) (100043630728189131/100000000000000000) ⟨(325898615672554369/1000000000000000000),(632183417875837337/500000000000000000),(72311072137227061/500000000000000000),(372174810754299263/125000000000000000),(1304227414373921/125000000000000000)⟩ ⟨(20357/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00893221211, Lean charge ≤ 0.00893221211. -/
def b011_9 : PairBlock :=
  ⟨.square (10159/31200) (325354887945084883/1000000000000000000) (1273128623347249537/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(156458333333/500000000000), (314166666667/1000000000000), (1000000000000000011/1000000000000000000), (21/50), (167227/1000000), (165071568217243407/125000000000000000), (476143927585531/500000000000000000), 4, 1157964547, (163357154401199981/1000000000000000000), 20, [((156458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (751/2400), 700, (8932212114749263/1000000000000000000)⟩

theorem b011_9_check : b011_9.check r 244 = true := by decide +kernel

def b011_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (397602818658734683237/10000000000000000000000), (21/50), (500000000000000005481531284109/500000000000000000000000000000), (332996069410112181463843712841/250000000000000000000000000000), (1310196629272845385429053/1000000000000000000000000000000)⟩
theorem b011_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325354887945084883/1000000000000000000):ℚ):ℝ)*ℓ + (((1273128623347249537/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10159/31200):ℚ)*ℓ)) (Real.exp (((751/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10159/31200) (751/2400) (624/5) b011_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10159/31200) (751/2400) (624/5) b011_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325354887945084883/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10159/31200) (751/2400) (624/5) b011_9_w := by decide +kernel
  have ed : ((1273128623347249537/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10159/31200) (751/2400) (624/5) b011_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_9 (10159/31200) (100043630728189131/100000000000000000) ⟨(325354887945084883/1000000000000000000),(1273128623347249537/1000000000000000000),(55514482113745833/500000000000000000),(2981612362312114961/1000000000000000000),(8032849888080221/1000000000000000000)⟩ ⟨(10159/31200),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_9 (10159/31200) (100043630728189131/100000000000000000) ⟨(325354887945084883/1000000000000000000),(1273128623347249537/1000000000000000000),(58528311379056529/500000000000000000),(2981612362312114961/1000000000000000000),(8468945788730791/1000000000000000000)⟩ ⟨(10159/31200),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_9 (10159/31200) (100043630728189131/100000000000000000) ⟨(325354887945084883/1000000000000000000),(1273128623347249537/1000000000000000000),(130111412969055779/1000000000000000000),(2981612362312114961/1000000000000000000),(1176681076395703/125000000000000000)⟩ ⟨(10159/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_9 (10159/31200) (100043630728189131/100000000000000000) ⟨(325354887945084883/1000000000000000000),(1273128623347249537/1000000000000000000),(72311072137227061/500000000000000000),(2981612362312114961/1000000000000000000),(5231643758599151/500000000000000000)⟩ ⟨(10159/31200),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00825817437, Lean charge ≤ 0.00825817437. -/
def b011_10 : PairBlock :=
  ⟨.square (20279/62400) (64959954183745647/200000000000000000) (640936117038034857/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(157083333333/500000000000), (315416666667/1000000000000), (100000000000000001/100000000000000000), (21/50), (165977/1000000), (329990649220418169/250000000000000000), (1003116926527277/1000000000000000000), 4, 990707210, (163357168653160397/1000000000000000000), 20, [((157083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (377/1200), 700, (825817437082419/100000000000000000)⟩

theorem b011_10_check : b011_10.check r 244 = true := by decide +kernel

def b011_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (6770448159045117199/200000000000000000000), (21/50), (250000000000000002344887233713/250000000000000000000000000000), (41624495734330809525398369667/31250000000000000000000000000), (168088556396824867210111/125000000000000000000000000000)⟩
theorem b011_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64959954183745647/200000000000000000):ℚ):ℝ)*ℓ + (((640936117038034857/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20279/62400):ℚ)*ℓ)) (Real.exp (((377/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20279/62400) (377/1200) (624/5) b011_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20279/62400) (377/1200) (624/5) b011_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((64959954183745647/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20279/62400) (377/1200) (624/5) b011_10_w := by decide +kernel
  have ed : ((640936117038034857/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20279/62400) (377/1200) (624/5) b011_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_10 (20279/62400) (100043630728189131/100000000000000000) ⟨(64959954183745647/200000000000000000),(640936117038034857/500000000000000000),(55514482113745833/500000000000000000),(186621312634119981/62500000000000000),(1007015470539763/125000000000000000)⟩ ⟨(20279/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_10 (20279/62400) (100043630728189131/100000000000000000) ⟨(64959954183745647/200000000000000000),(640936117038034857/500000000000000000),(58528311379056529/500000000000000000),(186621312634119981/62500000000000000),(8493483181922307/1000000000000000000)⟩ ⟨(20279/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_10 (20279/62400) (100043630728189131/100000000000000000) ⟨(64959954183745647/200000000000000000),(640936117038034857/500000000000000000),(130111412969055779/1000000000000000000),(186621312634119981/62500000000000000),(9440722547688829/1000000000000000000)⟩ ⟨(20279/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_10 (20279/62400) (100043630728189131/100000000000000000) ⟨(64959954183745647/200000000000000000),(640936117038034857/500000000000000000),(72311072137227061/500000000000000000),(186621312634119981/62500000000000000),(419744127649021/40000000000000000)⟩ ⟨(20279/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00761976013, Lean charge ≤ 0.00761976013. -/
def b011_11 : PairBlock :=
  ⟨.square (253/780) (64846666664207087/200000000000000000) (645298938127144679/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(157708333333/500000000000), (316666666667/1000000000000), (1000000000000000009/1000000000000000000), (21/50), (164727/1000000), (65966004577614963/50000000000000000), (211331807461679/200000000000000000), 4, 847608658, (6534287412449029/40000000000000000), 20, [((157708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (757/2400), 700, (7619760129729441/1000000000000000000)⟩

theorem b011_11_check : b011_11.check r 244 = true := by decide +kernel

def b011_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (139781659712355126927/5000000000000000000000), (21/50), (1000000000000000008024759292747/1000000000000000000000000000000), (166497929805979201813212952617/125000000000000000000000000000), (690064673599395595682461/500000000000000000000000000000)⟩
theorem b011_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64846666664207087/200000000000000000):ℚ):ℝ)*ℓ + (((645298938127144679/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((253/780):ℚ)*ℓ)) (Real.exp (((757/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (253/780) (757/2400) (624/5) b011_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (253/780) (757/2400) (624/5) b011_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((64846666664207087/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (253/780) (757/2400) (624/5) b011_11_w := by decide +kernel
  have ed : ((645298938127144679/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (253/780) (757/2400) (624/5) b011_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_11 (253/780) (100043630728189131/100000000000000000) ⟨(64846666664207087/200000000000000000),(645298938127144679/500000000000000000),(55514482113745833/500000000000000000),(2990384724684823357/1000000000000000000),(2020013162526869/250000000000000000)⟩ ⟨(253/780),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_11 (253/780) (100043630728189131/100000000000000000) ⟨(64846666664207087/200000000000000000),(645298938127144679/500000000000000000),(58528311379056529/500000000000000000),(2990384724684823357/1000000000000000000),(2129677786130173/250000000000000000)⟩ ⟨(253/780),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_11 (253/780) (100043630728189131/100000000000000000) ⟨(64846666664207087/200000000000000000),(645298938127144679/500000000000000000),(130111412969055779/1000000000000000000),(2990384724684823357/1000000000000000000),(4734382034834543/500000000000000000)⟩ ⟨(253/780),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_11 (253/780) (100043630728189131/100000000000000000) ⟨(64846666664207087/200000000000000000),(645298938127144679/500000000000000000),(72311072137227061/500000000000000000),(2990384724684823357/1000000000000000000),(5262386028004057/500000000000000000)⟩ ⟨(253/780),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0070056625, Lean charge ≤ 0.0070056625. -/
def b011_12 : PairBlock :=
  ⟨.square (20201/62400) (16182782153340919/50000000000000000) (1299305756085684739/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(158333333333/500000000000), (317916666667/1000000000000), (1000000000000000007/1000000000000000000), (21/50), (163477/1000000), (329660823005975439/250000000000000000), (1113058998008187/1000000000000000000), 4, 725179377, (32671440956321929/200000000000000000), 20, [((158333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19/60), 700, (1401132500006419/200000000000000000)⟩

theorem b011_12_check : b011_12.check r 244 = true := by decide +kernel

def b011_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (220724158126027475063/10000000000000000000000), (21/50), (40000000000000000274626262537/40000000000000000000000000000), (166497875275105169940234115653/125000000000000000000000000000), (708241631610019921961449/500000000000000000000000000000)⟩
theorem b011_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16182782153340919/50000000000000000):ℚ):ℝ)*ℓ + (((1299305756085684739/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20201/62400):ℚ)*ℓ)) (Real.exp (((19/60):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20201/62400) (19/60) (624/5) b011_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20201/62400) (19/60) (624/5) b011_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16182782153340919/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20201/62400) (19/60) (624/5) b011_12_w := by decide +kernel
  have ed : ((1299305756085684739/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20201/62400) (19/60) (624/5) b011_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_12 (20201/62400) (100043630728189131/100000000000000000) ⟨(16182782153340919/50000000000000000),(1299305756085684739/1000000000000000000),(55514482113745833/500000000000000000),(598988775680815537/200000000000000000),(8104641176125147/1000000000000000000)⟩ ⟨(20201/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_12 (20201/62400) (100043630728189131/100000000000000000) ⟨(16182782153340919/50000000000000000),(1299305756085684739/1000000000000000000),(58528311379056529/500000000000000000),(598988775680815537/200000000000000000),(4272317279298931/500000000000000000)⟩ ⟨(20201/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_12 (20201/62400) (100043630728189131/100000000000000000) ⟨(16182782153340919/50000000000000000),(1299305756085684739/1000000000000000000),(130111412969055779/1000000000000000000),(598988775680815537/200000000000000000),(2374394650913371/250000000000000000)⟩ ⟨(20201/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_12 (20201/62400) (100043630728189131/100000000000000000) ⟨(16182782153340919/50000000000000000),(1299305756085684739/1000000000000000000),(72311072137227061/500000000000000000),(598988775680815537/200000000000000000),(2111360028658231/200000000000000000)⟩ ⟨(20201/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00641517489, Lean charge ≤ 0.00641517489. -/
def b011_13 : PairBlock :=
  ⟨.square (10081/31200) (161533383635230887/500000000000000000) (261599215539500581/200000000000000000) (100043630728189131/100000000000000000),
   ⟨(158958333333/500000000000), (319166666667/1000000000000), (500000000000000003/500000000000000000), (21/50), (162227/1000000), (41185323994316979/31250000000000000), (146558668561007/125000000000000000), 4, 620433881, (163357227539105393/1000000000000000000), 20, [((158958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (763/2400), 700, (6415174894092937/1000000000000000000)⟩

theorem b011_13_check : b011_13.check r 244 = true := by decide +kernel

def b011_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (81001771539741116293/5000000000000000000000), (21/50), (100000000000000000587397557077/100000000000000000000000000000), (332995638615672389963852789253/250000000000000000000000000000), (1453794775870012049070249/1000000000000000000000000000000)⟩
theorem b011_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((161533383635230887/500000000000000000):ℚ):ℝ)*ℓ + (((261599215539500581/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10081/31200):ℚ)*ℓ)) (Real.exp (((763/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10081/31200) (763/2400) (624/5) b011_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10081/31200) (763/2400) (624/5) b011_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((161533383635230887/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10081/31200) (763/2400) (624/5) b011_13_w := by decide +kernel
  have ed : ((261599215539500581/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10081/31200) (763/2400) (624/5) b011_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_13 (10081/31200) (100043630728189131/100000000000000000) ⟨(161533383635230887/500000000000000000),(261599215539500581/200000000000000000),(55514482113745833/500000000000000000),(2999618841145024161/1000000000000000000),(8129894215293901/1000000000000000000)⟩ ⟨(10081/31200),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_13 (10081/31200) (100043630728189131/100000000000000000) ⟨(161533383635230887/500000000000000000),(261599215539500581/200000000000000000),(58528311379056529/500000000000000000),(2999618841145024161/1000000000000000000),(4285629280811509/500000000000000000)⟩ ⟨(10081/31200),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_13 (10081/31200) (100043630728189131/100000000000000000) ⟨(161533383635230887/500000000000000000),(261599215539500581/200000000000000000),(130111412969055779/1000000000000000000),(2999618841145024161/1000000000000000000),(4763585930034843/500000000000000000)⟩ ⟨(10081/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_13 (10081/31200) (100043630728189131/100000000000000000) ⟨(161533383635230887/500000000000000000),(261599215539500581/200000000000000000),(72311072137227061/500000000000000000),(2999618841145024161/1000000000000000000),(5294846900180107/500000000000000000)⟩ ⟨(10081/31200),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00585930212, Lean charge ≤ 0.00585930212. -/
def b011_14 : PairBlock :=
  ⟨.square (20123/62400) (322466772257994681/1000000000000000000) (329167260793905271/250000000000000000) (100043630728189131/100000000000000000),
   ⟨(159583333333/500000000000), (320416666667/1000000000000), (500000000000000003/500000000000000000), (21/50), (160977/1000000), (329294847688386699/250000000000000000), (1235050770537767/1000000000000000000), 4, 530817909, (20419656767333013/125000000000000000), 20, [((159583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (383/1200), 700, (1464825531015581/250000000000000000)⟩

theorem b011_14_check : b011_14.check r 244 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (103400107042950614443/10000000000000000000000), (21/50), (1000000000000000005025533783587/1000000000000000000000000000000), (332995523732672543509932647433/250000000000000000000000000000), (1492089109152163355784189/1000000000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((322466772257994681/1000000000000000000):ℚ):ℝ)*ℓ + (((329167260793905271/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20123/62400):ℚ)*ℓ)) (Real.exp (((383/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20123/62400) (383/1200) (624/5) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20123/62400) (383/1200) (624/5) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((322466772257994681/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20123/62400) (383/1200) (624/5) b011_14_w := by decide +kernel
  have ed : ((329167260793905271/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20123/62400) (383/1200) (624/5) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_14 (20123/62400) (100043630728189131/100000000000000000) ⟨(322466772257994681/1000000000000000000),(329167260793905271/250000000000000000),(55514482113745833/500000000000000000),(375551252521790493/125000000000000000),(8155816885079597/1000000000000000000)⟩ ⟨(20123/62400),0,(44605301046851523/62500000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_14 (20123/62400) (100043630728189131/100000000000000000) ⟨(322466772257994681/1000000000000000000),(329167260793905271/250000000000000000),(58528311379056529/500000000000000000),(375551252521790493/125000000000000000),(8598588548884451/1000000000000000000)⟩ ⟨(20123/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_14 (20123/62400) (100043630728189131/100000000000000000) ⟨(322466772257994681/1000000000000000000),(329167260793905271/250000000000000000),(130111412969055779/1000000000000000000),(375551252521790493/125000000000000000),(955754983591783/100000000000000000)⟩ ⟨(20123/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_14 (20123/62400) (100043630728189131/100000000000000000) ⟨(322466772257994681/1000000000000000000),(329167260793905271/250000000000000000),(72311072137227061/500000000000000000),(375551252521790493/125000000000000000),(212469193860669/20000000000000000)⟩ ⟨(20123/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00553405769, Lean charge ≤ 0.00553405769. -/
def b011_15 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (322183475601459291/1000000000000000000) (10342274935373877/7812500000000000) (100043630728189131/100000000000000000),
   ⟨(160208333333/500000000000), (321007862433/1000000000000), (200000000000000001/200000000000000000), (21/50), (20007/125000), (329150135443117863/250000000000000000), (1283288185627379/1000000000000000000), 4, 473181124, (20419659571261213/125000000000000000), 20, [((160208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (769/2400), 700, (5534057692296621/1000000000000000000)⟩

theorem b011_15_check : b011_15.check r 244 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (55141624464094679069/10000000000000000000000), (21/50), (250000000000000001074910403767/250000000000000000000000000000), (166497734174379955276770644679/125000000000000000000000000000), (755275206681574409785107/500000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((322183475601459291/1000000000000000000):ℚ):ℝ)*ℓ + (((10342274935373877/7812500000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((769/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (624/5) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (624/5) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((322183475601459291/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (624/5) b011_15_w := by decide +kernel
  have ed : ((10342274935373877/7812500000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (769/2400) (624/5) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_15 (25841947833333333333333378151/80207573333333333333333472000) (100043630728189131/100000000000000000) ⟨(322183475601459291/1000000000000000000),(10342274935373877/7812500000000000),(26246466125283177/200000000000000000),(1503230242179724907/500000000000000000),(4826495039679553/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(155181065629494797/200000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_15 (25841947833333333333333378151/80207573333333333333333472000) (100043630728189131/100000000000000000) ⟨(322183475601459291/1000000000000000000),(10342274935373877/7812500000000000),(69178405502951957/500000000000000000),(1503230242179724907/500000000000000000),(2544260468584023/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(39834428366979427/50000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_15 (25841947833333333333333378151/80207573333333333333333472000) (100043630728189131/100000000000000000) ⟨(322183475601459291/1000000000000000000),(10342274935373877/7812500000000000),(72311072137227061/500000000000000000),(1503230242179724907/500000000000000000),(10637897820401411/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job11.block.steps, PrimeHeightJob r job11 s := by
  intro s hs
  change s∈[s11_0,s11_1,s11_2,s11_3,s11_4,s11_5,s11_6,s11_7,s11_8,s11_9,s11_10,s11_11,s11_12,s11_13,s11_14,s11_15,s11_16,s11_17,s11_18,s11_19,s11_20,s11_21,s11_22,s11_23,s11_24,s11_25,s11_26,s11_27,s11_28,s11_29,s11_30,s11_31,s11_32,s11_33,s11_34,s11_35,s11_36,s11_37,s11_38,s11_39,s11_40,s11_41,s11_42,s11_43,s11_44,s11_45,s11_46,s11_47,s11_48,s11_49,s11_50,s11_51,s11_52,s11_53,s11_54,s11_55,s11_56,s11_57,s11_58,s11_59,s11_60,s11_61,s11_62,s11_63,s11_64,s11_65,s11_66,s11_67,s11_68,s11_69,s11_70] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_0_paid pe
  · exact s11_1_paid pe
  · exact s11_2_paid pe
  · exact s11_3_paid pe
  · exact s11_4_paid pe
  · exact s11_5_paid pe
  · exact s11_6_paid pe
  · exact s11_7_paid pe
  · exact s11_8_paid pe
  · exact s11_9_paid pe
  · exact s11_10_paid pe
  · exact s11_11_paid pe
  · exact s11_12_paid pe
  · exact s11_13_paid pe
  · exact s11_14_paid pe
  · exact s11_15_paid pe
  · exact s11_16_paid pe
  · exact s11_17_paid pe
  · exact s11_18_paid pe
  · exact s11_19_paid pe
  · exact s11_20_paid pe
  · exact s11_21_paid pe
  · exact s11_22_paid pe
  · exact s11_23_paid pe
  · exact s11_24_paid pe
  · exact s11_25_paid pe
  · exact s11_26_paid pe
  · exact s11_27_paid pe
  · exact s11_28_paid pe
  · exact s11_29_paid pe
  · exact s11_30_paid pe
  · exact s11_31_paid pe
  · exact s11_32_paid pe
  · exact s11_33_paid pe
  · exact s11_34_paid pe
  · exact s11_35_paid pe
  · exact s11_36_paid pe
  · exact s11_37_paid pe
  · exact s11_38_paid pe
  · exact s11_39_paid pe
  · exact s11_40_paid pe
  · exact s11_41_paid pe
  · exact s11_42_paid pe
  · exact s11_43_paid pe
  · exact s11_44_paid pe
  · exact s11_45_paid pe
  · exact s11_46_paid pe
  · exact s11_47_paid pe
  · exact s11_48_paid pe
  · exact s11_49_paid pe
  · exact s11_50_paid pe
  · exact s11_51_paid pe
  · exact s11_52_paid pe
  · exact s11_53_paid pe
  · exact s11_54_paid pe
  · exact s11_55_paid pe
  · exact s11_56_paid pe
  · exact s11_57_paid pe
  · exact s11_58_paid pe
  · exact s11_59_paid pe
  · exact s11_60_paid pe
  · exact s11_61_paid pe
  · exact s11_62_paid pe
  · exact s11_63_paid pe
  · exact s11_64_paid pe
  · exact s11_65_paid pe
  · exact s11_66_paid pe
  · exact s11_67_paid pe
  · exact s11_68_paid pe
  · exact s11_69_paid pe
  · exact s11_70_paid pe
#print axioms paid11
def s12_0 := job12.block.steps[0]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00513868362, Lean charge ≤ 0.00513868362. -/
def b012_16 : PairBlock :=
  ⟨.square (20071/62400) (80412498428408341/250000000000000000) (83063202599999009/62500000000000000) (100043630728189131/100000000000000000),
   ⟨(10031495701/31250000000), (161041666667/500000000000), (250000000000000001/250000000000000000), (21/50), (159223/1000000), (164507194216637967/125000000000000000), (664268594454011/500000000000000000), 4, 426460539, (40839324800642289/250000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (12873630833333333333333355449/40103786666666666666666736000), 700, (5138683617382851/1000000000000000000)⟩

theorem b012_16_check : b012_16.check r 244 = true := by decide +kernel

def b012_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10001871967473778263/5000000000000000000000), (21/50), (1000000000000000003993829089487/1000000000000000000000000000000), (332995365834313208096848769937/250000000000000000000000000000), (1544721895597301050410021/1000000000000000000000000000000)⟩
theorem b012_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80412498428408341/250000000000000000):ℚ):ℝ)*ℓ + (((83063202599999009/62500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20071/62400):ℚ)*ℓ)) (Real.exp (((12873630833333333333333355449/40103786666666666666666736000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (624/5) b012_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (624/5) b012_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((80412498428408341/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (624/5) b012_16_w := by decide +kernel
  have ed : ((83063202599999009/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (624/5) b012_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  LocalHeight.absolute pe context job12 s12_0 b012_16 (20071/62400) (100043630728189131/100000000000000000) ⟨(80412498428408341/250000000000000000),(83063202599999009/62500000000000000),(58528311379056529/500000000000000000),(3010918677695886537/1000000000000000000),(4317890308668101/500000000000000000)⟩ ⟨(20071/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_16_check rfl (b012_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  LocalHeight.absolute pe context job12 s12_1 b012_16 (20071/62400) (100043630728189131/100000000000000000) ⟨(80412498428408341/250000000000000000),(83063202599999009/62500000000000000),(130111412969055779/1000000000000000000),(3010918677695886537/1000000000000000000),(4799444882901859/500000000000000000)⟩ ⟨(20071/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_16_check rfl (b012_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  LocalHeight.absolute pe context job12 s12_2 b012_16 (20071/62400) (100043630728189131/100000000000000000) ⟨(80412498428408341/250000000000000000),(83063202599999009/62500000000000000),(137175039778247799/1000000000000000000),(3010918677695886537/1000000000000000000),(1265000563175323/125000000000000000)⟩ ⟨(20071/62400),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_16_check rfl (b012_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  LocalHeight.absolute pe context job12 s12_3 b012_16 (20071/62400) (100043630728189131/100000000000000000) ⟨(80412498428408341/250000000000000000),(83063202599999009/62500000000000000),(72311072137227061/500000000000000000),(3010918677695886537/1000000000000000000),(1066941007638433/100000000000000000)⟩ ⟨(20071/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_16_check rfl (b012_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00474762437, Lean charge ≤ 0.00474762437. -/
def b012_17 : PairBlock :=
  ⟨.square (313/975) (12841025641025641/40000000000000000) (1331980975063974539/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(322083333333/1000000000000), (161666666667/500000000000), (250000000000000001/250000000000000000), (21/50), (158589/1000000), (164453935919174979/125000000000000000), (682021360275007/500000000000000000), 4, 394018019, (163357318075953761/1000000000000000000), 20, [((322083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (313/975), 700, (4747624368673861/1000000000000000000)⟩

theorem b012_17_check : b012_17.check r 244 = true := by decide +kernel

theorem b012_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12841025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331980975063974539/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((313/975):ℚ)*ℓ)) (Real.exp (((313/975):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (313/975) (624/5) (8324881094149840872946584921/6250000000000000000000000000) (39635283386375684471693/25000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (313/975) (624/5) (8324881094149840872946584921/6250000000000000000000000000) (39635283386375684471693/25000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  LocalHeight.absolute pe context job12 s12_4 b012_17 (313/975) (100043630728189131/100000000000000000) ⟨(12841025641025641/40000000000000000),(1331980975063974539/1000000000000000000),(58528311379056529/500000000000000000),(754094128907385611/250000000000000000),(4333539973329977/500000000000000000)⟩ ⟨(313/975),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_17_check rfl (b012_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  LocalHeight.absolute pe context job12 s12_5 b012_17 (313/975) (100043630728189131/100000000000000000) ⟨(12841025641025641/40000000000000000),(1331980975063974539/1000000000000000000),(130111412969055779/1000000000000000000),(754094128907385611/250000000000000000),(37631561587091/3906250000000000)⟩ ⟨(313/975),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_17_check rfl (b012_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  LocalHeight.absolute pe context job12 s12_6 b012_17 (313/975) (100043630728189131/100000000000000000) ⟨(12841025641025641/40000000000000000),(1331980975063974539/1000000000000000000),(137175039778247799/1000000000000000000),(754094128907385611/250000000000000000),(10156683222452967/1000000000000000000)⟩ ⟨(313/975),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_17_check rfl (b012_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  LocalHeight.absolute pe context job12 s12_7 b012_17 (313/975) (100043630728189131/100000000000000000) ⟨(12841025641025641/40000000000000000),(1331980975063974539/1000000000000000000),(72311072137227061/500000000000000000),(754094128907385611/250000000000000000),(5354040023323707/500000000000000000)⟩ ⟨(313/975),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_17_check rfl (b012_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00442098032, Lean charge ≤ 0.00442098032. -/
def b012_18 : PairBlock :=
  ⟨.square (19993/62400) (12816025641025641/40000000000000000) (665990236964557491/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(323333333333/1000000000000), (162291666667/500000000000), (1000000000000000003/1000000000000000000), (21/50), (158277/1000000), (6577088262264789/5000000000000000), (27637245911737/20000000000000000), 4, 378970756, (163357327926626399/1000000000000000000), 20, [((323333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19993/62400), 700, (4420980315597429/1000000000000000000)⟩

theorem b012_18_check : b012_18.check r 244 = true := by decide +kernel

theorem b012_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12816025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665990236964557491/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19993/62400):ℚ)*ℓ)) (Real.exp (((19993/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19993/62400) (624/5) (66599023696455749124420930903/50000000000000000000000000000) (325434514750291859689699/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19993/62400) (624/5) (66599023696455749124420930903/50000000000000000000000000000) (325434514750291859689699/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  LocalHeight.absolute pe context job12 s12_8 b012_18 (19993/62400) (100043630728189131/100000000000000000) ⟨(12816025641025641/40000000000000000),(665990236964557491/500000000000000000),(58528311379056529/500000000000000000),(3022073872043733167/1000000000000000000),(1087479304609311/125000000000000000)⟩ ⟨(19993/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_18_check rfl (b012_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  LocalHeight.absolute pe context job12 s12_9 b012_18 (19993/62400) (100043630728189131/100000000000000000) ⟨(12816025641025641/40000000000000000),(665990236964557491/500000000000000000),(130111412969055779/1000000000000000000),(3022073872043733167/1000000000000000000),(9670087215122011/1000000000000000000)⟩ ⟨(19993/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_18_check rfl (b012_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_10 := job12.block.steps[10]'(by decide +kernel)
theorem s12_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_10 :=
  LocalHeight.absolute pe context job12 s12_10 b012_18 (19993/62400) (100043630728189131/100000000000000000) ⟨(12816025641025641/40000000000000000),(665990236964557491/500000000000000000),(137175039778247799/1000000000000000000),(3022073872043733167/1000000000000000000),(10195067197594463/1000000000000000000)⟩ ⟨(19993/62400),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_18_check rfl (b012_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_11 := job12.block.steps[11]'(by decide +kernel)
theorem s12_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_11 :=
  LocalHeight.absolute pe context job12 s12_11 b012_18 (19993/62400) (100043630728189131/100000000000000000) ⟨(12816025641025641/40000000000000000),(665990236964557491/500000000000000000),(72311072137227061/500000000000000000),(3022073872043733167/1000000000000000000),(67178424074169/6250000000000000)⟩ ⟨(19993/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_18_check rfl (b012_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_12 := job12.block.steps[12]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00409338255, Lean charge ≤ 0.00409338255. -/
def b012_19 : PairBlock :=
  ⟨.square (9977/31200) (12791025641025641/40000000000000000) (1331979959593887911/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(324583333333/1000000000000), (162916666667/500000000000), (1000000000000000003/1000000000000000000), (21/50), (39491/250000), (82200020325324303/62500000000000000), (349993224891899/250000000000000000), 4, 364452651, (81678669100948717/500000000000000000), 20, [((324583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9977/31200), 700, (818676509602027/200000000000000000)⟩

theorem b012_19_check : b012_19.check r 244 = true := by decide +kernel

theorem b012_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12791025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331979959593887911/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9977/31200):ℚ)*ℓ)) (Real.exp (((9977/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9977/31200) (624/5) (332994989898471977865993498423/250000000000000000000000000000) (1670033842674044668833859/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9977/31200) (624/5) (332994989898471977865993498423/250000000000000000000000000000) (1670033842674044668833859/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_12 :=
  LocalHeight.absolute pe context job12 s12_12 b012_19 (9977/31200) (100043630728189131/100000000000000000) ⟨(12791025641025641/40000000000000000),(1331979959593887911/1000000000000000000),(58528311379056529/500000000000000000),(756948198141579233/250000000000000000),(8732774962013623/1000000000000000000)⟩ ⟨(9977/31200),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_19_check rfl (b012_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_13 := job12.block.steps[13]'(by decide +kernel)
theorem s12_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_13 :=
  LocalHeight.absolute pe context job12 s12_13 b012_19 (9977/31200) (100043630728189131/100000000000000000) ⟨(12791025641025641/40000000000000000),(1331979959593887911/1000000000000000000),(130111412969055779/1000000000000000000),(756948198141579233/250000000000000000),(4853350723249163/500000000000000000)⟩ ⟨(9977/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_19_check rfl (b012_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_14 := job12.block.steps[14]'(by decide +kernel)
theorem s12_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_14 :=
  LocalHeight.absolute pe context job12 s12_14 b012_19 (9977/31200) (100043630728189131/100000000000000000) ⟨(12791025641025641/40000000000000000),(1331979959593887911/1000000000000000000),(137175039778247799/1000000000000000000),(756948198141579233/250000000000000000),(5116834590658301/500000000000000000)⟩ ⟨(9977/31200),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_19_check rfl (b012_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_15 := job12.block.steps[15]'(by decide +kernel)
theorem s12_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_15 :=
  LocalHeight.absolute pe context job12 s12_15 b012_19 (9977/31200) (100043630728189131/100000000000000000) ⟨(12791025641025641/40000000000000000),(1331979959593887911/1000000000000000000),(72311072137227061/500000000000000000),(756948198141579233/250000000000000000),(10789245501149067/1000000000000000000)⟩ ⟨(9977/31200),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_19_check rfl (b012_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_16 := job12.block.steps[16]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00376311323, Lean charge ≤ 0.00376311323. -/
def b012_20 : PairBlock :=
  ⟨.square (3983/12480) (12766025641025641/40000000000000000) (665989715855291563/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(325833333333/1000000000000), (163541666667/500000000000), (1000000000000000003/1000000000000000000), (21/50), (39413/250000), (65749042884532623/50000000000000000), (283652371822459/200000000000000000), 4, 350534468, (163357348851683269/1000000000000000000), 20, [((325833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (3983/12480), 700, (3763113230547463/1000000000000000000)⟩

theorem b012_20_check : b012_20.check r 244 = true := by decide +kernel

theorem b012_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12766025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665989715855291563/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((3983/12480):ℚ)*ℓ)) (Real.exp (((3983/12480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (3983/12480) (624/5) (332994857927645781521380990761/250000000000000000000000000000) (1714024118072826206336413/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (3983/12480) (624/5) (332994857927645781521380990761/250000000000000000000000000000) (1714024118072826206336413/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_16 :=
  LocalHeight.absolute pe context job12 s12_16 b012_20 (3983/12480) (100043630728189131/100000000000000000) ⟨(12766025641025641/40000000000000000),(665989715855291563/500000000000000000),(58528311379056529/500000000000000000),(758383349970669591/250000000000000000),(1753180586746461/200000000000000000)⟩ ⟨(3983/12480),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_20_check rfl (b012_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_17 := job12.block.steps[17]'(by decide +kernel)
theorem s12_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_17 :=
  LocalHeight.absolute pe context job12 s12_17 b012_20 (3983/12480) (100043630728189131/100000000000000000) ⟨(12766025641025641/40000000000000000),(665989715855291563/500000000000000000),(130111412969055779/1000000000000000000),(758383349970669591/250000000000000000),(9743524029514611/1000000000000000000)⟩ ⟨(3983/12480),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_20_check rfl (b012_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_18 := job12.block.steps[18]'(by decide +kernel)
theorem s12_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_18 :=
  LocalHeight.absolute pe context job12 s12_18 b012_20 (3983/12480) (100043630728189131/100000000000000000) ⟨(12766025641025641/40000000000000000),(665989715855291563/500000000000000000),(137175039778247799/1000000000000000000),(758383349970669591/250000000000000000),(10272490827894201/1000000000000000000)⟩ ⟨(3983/12480),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_20_check rfl (b012_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_19 := job12.block.steps[19]'(by decide +kernel)
theorem s12_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_19 :=
  LocalHeight.absolute pe context job12 s12_19 b012_20 (3983/12480) (100043630728189131/100000000000000000) ⟨(12766025641025641/40000000000000000),(665989715855291563/500000000000000000),(72311072137227061/500000000000000000),(758383349970669591/250000000000000000),(2166034947715469/200000000000000000)⟩ ⟨(3983/12480),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_20_check rfl (b012_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_20 := job12.block.steps[20]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0034301475, Lean charge ≤ 0.0034301475. -/
def b012_21 : PairBlock :=
  ⟨.square (4969/15600) (12741025641025641/40000000000000000) (1331978889922331409/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(327083333333/1000000000000), (164166666667/500000000000), (500000000000000001/500000000000000000), (21/50), (157339/1000000), (328689451459262037/250000000000000000), (1436849513579321/1000000000000000000), 4, 337105737, (163357359960512369/1000000000000000000), 20, [((327083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (4969/15600), 700, (53596054639897/15625000000000000)⟩

theorem b012_21_check : b012_21.check r 244 = true := by decide +kernel

theorem b012_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12741025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331978889922331409/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4969/15600):ℚ)*ℓ)) (Real.exp (((4969/15600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4969/15600) (624/5) (166497361240291426170635033049/125000000000000000000000000000) (879586569524609788322317/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4969/15600) (624/5) (166497361240291426170635033049/125000000000000000000000000000) (879586569524609788322317/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_20 :=
  LocalHeight.absolute pe context job12 s12_20 b012_21 (4969/15600) (100043630728189131/100000000000000000) ⟨(12741025641025641/40000000000000000),(1331978889922331409/1000000000000000000),(58528311379056529/500000000000000000),(3039295817611301087/1000000000000000000),(2199804944276301/250000000000000000)⟩ ⟨(4969/15600),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_21_check rfl (b012_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_21 := job12.block.steps[21]'(by decide +kernel)
theorem s12_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_21 :=
  LocalHeight.absolute pe context job12 s12_21 b012_21 (4969/15600) (100043630728189131/100000000000000000) ⟨(12741025641025641/40000000000000000),(1331978889922331409/1000000000000000000),(130111412969055779/1000000000000000000),(3039295817611301087/1000000000000000000),(9780556548177603/1000000000000000000)⟩ ⟨(4969/15600),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_21_check rfl (b012_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_22 := job12.block.steps[22]'(by decide +kernel)
theorem s12_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_22 :=
  LocalHeight.absolute pe context job12 s12_22 b012_21 (4969/15600) (100043630728189131/100000000000000000) ⟨(12741025641025641/40000000000000000),(1331978889922331409/1000000000000000000),(137175039778247799/1000000000000000000),(3039295817611301087/1000000000000000000),(128894172591603/12500000000000000)⟩ ⟨(4969/15600),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_21_check rfl (b012_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_23 := job12.block.steps[23]'(by decide +kernel)
theorem s12_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_23 :=
  LocalHeight.absolute pe context job12 s12_23 b012_21 (4969/15600) (100043630728189131/100000000000000000) ⟨(12741025641025641/40000000000000000),(1331978889922331409/1000000000000000000),(72311072137227061/500000000000000000),(3039295817611301087/1000000000000000000),(2717834331203911/250000000000000000)⟩ ⟨(4969/15600),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_21_check rfl (b012_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_24 := job12.block.steps[24]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00309761357, Lean charge ≤ 0.00309761357. -/
def b012_22 : PairBlock :=
  ⟨.square (19837/62400) (12716025641025641/40000000000000000) (133197833386286327/100000000000000000) (100043630728189131/100000000000000000),
   ⟨(328333333333/1000000000000), (164791666667/500000000000), (500000000000000001/500000000000000000), (21/50), (157027/1000000), (16431656966750247/12500000000000000), (72781011083251/50000000000000000), 4, 324231913, (40839342868559383/250000000000000000), 20, [((328333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19837/62400), 700, (3097613566620269/1000000000000000000)⟩

theorem b012_22_check : b012_22.check r 244 = true := by decide +kernel

theorem b012_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12716025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((133197833386286327/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19837/62400):ℚ)*ℓ)) (Real.exp (((19837/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19837/62400) (624/5) (166497291732857908832277050511/125000000000000000000000000000) (902755714030389240983163/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19837/62400) (624/5) (166497291732857908832277050511/125000000000000000000000000000) (902755714030389240983163/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_24 :=
  LocalHeight.absolute pe context job12 s12_24 b012_22 (19837/62400) (100043630728189131/100000000000000000) ⟨(12716025641025641/40000000000000000),(133197833386286327/100000000000000000),(58528311379056529/500000000000000000),(12180320681250693/4000000000000000),(2208181732695057/250000000000000000)⟩ ⟨(19837/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_22_check rfl (b012_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_25 := job12.block.steps[25]'(by decide +kernel)
theorem s12_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_25 :=
  LocalHeight.absolute pe context job12 s12_25 b012_22 (19837/62400) (100043630728189131/100000000000000000) ⟨(12716025641025641/40000000000000000),(133197833386286327/100000000000000000),(130111412969055779/1000000000000000000),(12180320681250693/4000000000000000),(2454450150395259/250000000000000000)⟩ ⟨(19837/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_22_check rfl (b012_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_26 := job12.block.steps[26]'(by decide +kernel)
theorem s12_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_26 :=
  LocalHeight.absolute pe context job12 s12_26 b012_22 (19837/62400) (100043630728189131/100000000000000000) ⟨(12716025641025641/40000000000000000),(133197833386286327/100000000000000000),(137175039778247799/1000000000000000000),(12180320681250693/4000000000000000),(2070159961105151/200000000000000000)⟩ ⟨(19837/62400),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_22_check rfl (b012_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_27 := job12.block.steps[27]'(by decide +kernel)
theorem s12_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_27 :=
  LocalHeight.absolute pe context job12 s12_27 b012_22 (19837/62400) (100043630728189131/100000000000000000) ⟨(12716025641025641/40000000000000000),(133197833386286327/100000000000000000),(72311072137227061/500000000000000000),(12180320681250693/4000000000000000),(10912735037297313/1000000000000000000)⟩ ⟨(19837/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_22_check rfl (b012_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_28 := job12.block.steps[28]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00276795265, Lean charge ≤ 0.00276795265. -/
def b012_23 : PairBlock :=
  ⟨.square (9899/31200) (12691025641025641/40000000000000000) (1331977763156261333/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(329583333333/1000000000000), (165416666667/500000000000), (500000000000000001/500000000000000000), (21/50), (78357/500000), (82143976880564547/62500000000000000), (368674373145151/250000000000000000), 4, 311810815, (163357383484244479/1000000000000000000), 20, [((329583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9899/31200), 700, (691988162573933/250000000000000000)⟩

theorem b012_23_check : b012_23.check r 244 = true := by decide +kernel

theorem b012_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12691025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331977763156261333/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9899/31200):ℚ)*ℓ)) (Real.exp (((9899/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9899/31200) (624/5) (33299444078906533338501179043/25000000000000000000000000000) (185307031155553832940319/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9899/31200) (624/5) (33299444078906533338501179043/25000000000000000000000000000) (185307031155553832940319/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_28 :=
  LocalHeight.absolute pe context job12 s12_28 b012_23 (9899/31200) (100043630728189131/100000000000000000) ⟨(12691025641025641/40000000000000000),(1331977763156261333/1000000000000000000),(58528311379056529/500000000000000000),(1525443291749147853/500000000000000000),(1773285169426817/200000000000000000)⟩ ⟨(9899/31200),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_23_check rfl (b012_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_29 := job12.block.steps[29]'(by decide +kernel)
theorem s12_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_29 :=
  LocalHeight.absolute pe context job12 s12_29 b012_23 (9899/31200) (100043630728189131/100000000000000000) ⟨(12691025641025641/40000000000000000),(1331977763156261333/1000000000000000000),(130111412969055779/1000000000000000000),(1525443291749147853/500000000000000000),(2463814451019639/250000000000000000)⟩ ⟨(9899/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_23_check rfl (b012_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_30 := job12.block.steps[30]'(by decide +kernel)
theorem s12_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_30 :=
  LocalHeight.absolute pe context job12 s12_30 b012_23 (9899/31200) (100043630728189131/100000000000000000) ⟨(12691025641025641/40000000000000000),(1331977763156261333/1000000000000000000),(137175039778247799/1000000000000000000),(1525443291749147853/500000000000000000),(519514526224107/50000000000000000)⟩ ⟨(9899/31200),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_23_check rfl (b012_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_31 := job12.block.steps[31]'(by decide +kernel)
theorem s12_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_31 :=
  LocalHeight.absolute pe context job12 s12_31 b012_23 (9899/31200) (100043630728189131/100000000000000000) ⟨(12691025641025641/40000000000000000),(1331977763156261333/1000000000000000000),(72311072137227061/500000000000000000),(1525443291749147853/500000000000000000),(2190873934083497/200000000000000000)⟩ ⟨(9899/31200),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_23_check rfl (b012_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_32 := job12.block.steps[32]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.0024603035, Lean charge ≤ 0.0024603035. -/
def b012_24 : PairBlock :=
  ⟨.square (19759/62400) (12666025641025641/40000000000000000) (1331977177416706201/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(330833333333/1000000000000), (166041666667/500000000000), (500000000000000001/500000000000000000), (21/50), (78201/500000), (328518112083237603/250000000000000000), (1493962638920799/1000000000000000000), 3, 299902985, (40831180704972033/250000000000000000), 20, [((330833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19759/62400), 700, (615075874783183/250000000000000000)⟩

theorem b012_24_check : b012_24.check r 244 = true := by decide +kernel

theorem b012_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12666025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331977177416706201/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19759/62400):ℚ)*ℓ)) (Real.exp (((19759/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19759/62400) (624/5) (332994294354176550335751967989/250000000000000000000000000000) (1901881941149888082677337/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19759/62400) (624/5) (332994294354176550335751967989/250000000000000000000000000000) (1901881941149888082677337/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_32 :=
  LocalHeight.absolute pe context job12 s12_32 b012_24 (19759/62400) (100043630728189131/100000000000000000) ⟨(12666025641025641/40000000000000000),(1331977177416706201/1000000000000000000),(58528311379056529/500000000000000000),(611343036727958847/200000000000000000),(445015899621497/50000000000000000)⟩ ⟨(19759/62400),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_24_check rfl (b012_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_33 := job12.block.steps[33]'(by decide +kernel)
theorem s12_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_33 :=
  LocalHeight.absolute pe context job12 s12_33 b012_24 (19759/62400) (100043630728189131/100000000000000000) ⟨(12666025641025641/40000000000000000),(1331977177416706201/1000000000000000000),(130111412969055779/1000000000000000000),(611343036727958847/200000000000000000),(2473232446364739/250000000000000000)⟩ ⟨(19759/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_24_check rfl (b012_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_34 := job12.block.steps[34]'(by decide +kernel)
theorem s12_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_34 :=
  LocalHeight.absolute pe context job12 s12_34 b012_24 (19759/62400) (100043630728189131/100000000000000000) ⟨(12666025641025641/40000000000000000),(1331977177416706201/1000000000000000000),(137175039778247799/1000000000000000000),(611343036727958847/200000000000000000),(10430007682465897/1000000000000000000)⟩ ⟨(19759/62400),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_24_check rfl (b012_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_35 := job12.block.steps[35]'(by decide +kernel)
theorem s12_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_35 :=
  LocalHeight.absolute pe context job12 s12_35 b012_24 (19759/62400) (100043630728189131/100000000000000000) ⟨(12666025641025641/40000000000000000),(1331977177416706201/1000000000000000000),(72311072137227061/500000000000000000),(611343036727958847/200000000000000000),(1374530379465981/125000000000000000)⟩ ⟨(19759/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_24_check rfl (b012_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_36 := job12.block.steps[36]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00218606309, Lean charge ≤ 0.00218606309. -/
def b012_25 : PairBlock :=
  ⟨.square (493/1560) (12641025641025641/40000000000000000) (332994144062053907/250000000000000000) (100043630728189131/100000000000000000),
   ⟨(332083333333/1000000000000), (166666666667/500000000000), (500000000000000001/500000000000000000), (21/50), (156089/1000000), (41057421591282531/31250000000000000), (189192802905823/125000000000000000), 3, 288413911, (81662367900791361/500000000000000000), 20, [((332083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (493/1560), 700, (1093031543610863/500000000000000000)⟩

theorem b012_25_check : b012_25.check r 244 = true := by decide +kernel

theorem b012_25_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12641025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((332994144062053907/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((493/1560):ℚ)*ℓ)) (Real.exp (((493/1560):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (493/1560) (624/5) (332994144062053907137964756121/250000000000000000000000000000) (1951979315364287345081293/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (493/1560) (624/5) (332994144062053907137964756121/250000000000000000000000000000) (1951979315364287345081293/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_36 :=
  LocalHeight.absolute pe context job12 s12_36 b012_25 (493/1560) (100043630728189131/100000000000000000) ⟨(12641025641025641/40000000000000000),(332994144062053907/250000000000000000),(58528311379056529/500000000000000000),(3062566098178137243/1000000000000000000),(8934404846977183/1000000000000000000)⟩ ⟨(493/1560),0,(732801430228361409/1000000000000000000),(1000000),(5)⟩
    b012_25_check rfl (b012_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_37 := job12.block.steps[37]'(by decide +kernel)
theorem s12_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_37 :=
  LocalHeight.absolute pe context job12 s12_37 b012_25 (493/1560) (100043630728189131/100000000000000000) ⟨(12641025641025641/40000000000000000),(332994144062053907/250000000000000000),(130111412969055779/1000000000000000000),(3062566098178137243/1000000000000000000),(993081819112377/100000000000000000)⟩ ⟨(493/1560),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_25_check rfl (b012_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_38 := job12.block.steps[38]'(by decide +kernel)
theorem s12_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_38 :=
  LocalHeight.absolute pe context job12 s12_38 b012_25 (493/1560) (100043630728189131/100000000000000000) ⟨(12641025641025641/40000000000000000),(332994144062053907/250000000000000000),(137175039778247799/1000000000000000000),(3062566098178137243/1000000000000000000),(2617488253551467/250000000000000000)⟩ ⟨(493/1560),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_25_check rfl (b012_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_39 := job12.block.steps[39]'(by decide +kernel)
theorem s12_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_39 :=
  LocalHeight.absolute pe context job12 s12_39 b012_25 (493/1560) (100043630728189131/100000000000000000) ⟨(12641025641025641/40000000000000000),(332994144062053907/250000000000000000),(72311072137227061/500000000000000000),(3062566098178137243/1000000000000000000),(220767139242681/20000000000000000)⟩ ⟨(493/1560),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_25_check rfl (b012_25_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_40 := job12.block.steps[40]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00401087175, Lean charge ≤ 0.00401087175. -/
def b012_26 : PairBlock :=
  ⟨.square (19801/62400) (79330929487179487/250000000000000000) (1331977807585504757/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(333333333333/1000000000000), (167291666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (30963/200000), (82053058914944529/62500000000000000), (398980361685157/250000000000000000), 3, 246017197, (81662397099518257/500000000000000000), 20, [((333333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19801/62400), 700, (802174350523041/200000000000000000)⟩

theorem b012_26_check : b012_26.check r 244 = true := by decide +kernel

theorem b012_26_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79330929487179487/250000000000000000):ℚ):ℝ)*ℓ + (((1331977807585504757/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19801/62400):ℚ)*ℓ)) (Real.exp (((19801/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19801/62400) (624/5) (332994451896376189425494087637/250000000000000000000000000000) (1849367874603524835304121/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19801/62400) (624/5) (332994451896376189425494087637/250000000000000000000000000000) (1849367874603524835304121/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_40 :=
  LocalHeight.absolute pe context job12 s12_40 b012_26 (19801/62400) (100043630728189131/100000000000000000) ⟨(79330929487179487/250000000000000000),(1331977807585504757/1000000000000000000),(310647171984830141/1000000000000000000),(762609787561337013/250000000000000000),(23522998167192471/1000000000000000000)⟩ ⟨(19801/62400),0,(596886861990175571/500000000000000000),(1000000),(5)⟩
    b012_26_check rfl (b012_26_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_41 := job12.block.steps[41]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00194104979, Lean charge ≤ 0.00194104979. -/
def b012_27 : PairBlock :=
  ⟨.square (19681/62400) (12616025641025641/40000000000000000) (1331975959244376821/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(333333333333/1000000000000), (167291666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (155777/1000000), (328400054904558423/250000000000000000), (1533315031813859/1000000000000000000), 3, 277399593, (163324749256435569/1000000000000000000), 20, [((333333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19681/62400), 700, (1941049793512469/1000000000000000000)⟩

theorem b012_27_check : b012_27.check r 244 = true := by decide +kernel

theorem b012_27_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12616025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331975959244376821/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19681/62400):ℚ)*ℓ)) (Real.exp (((19681/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19681/62400) (624/5) (332993989811094205431461570097/250000000000000000000000000000) (2003396301931522846143301/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19681/62400) (624/5) (332993989811094205431461570097/250000000000000000000000000000) (2003396301931522846143301/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_41 :=
  LocalHeight.absolute pe context job12 s12_41 b012_27 (19681/62400) (100043630728189131/100000000000000000) ⟨(12616025641025641/40000000000000000),(1331975959244376821/1000000000000000000),(130111412969055779/1000000000000000000),(3068439455532960359/1000000000000000000),(1993784936453451/200000000000000000)⟩ ⟨(19681/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_27_check rfl (b012_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_42 := job12.block.steps[42]'(by decide +kernel)
theorem s12_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_42 :=
  LocalHeight.absolute pe context job12 s12_42 b012_27 (19681/62400) (100043630728189131/100000000000000000) ⟨(12616025641025641/40000000000000000),(1331975959244376821/1000000000000000000),(137175039778247799/1000000000000000000),(3068439455532960359/1000000000000000000),(10510128271080991/1000000000000000000)⟩ ⟨(19681/62400),0,(793278822965352947/1000000000000000000),(1000000),(5)⟩
    b012_27_check rfl (b012_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_43 := job12.block.steps[43]'(by decide +kernel)
theorem s12_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_43 :=
  LocalHeight.absolute pe context job12 s12_43 b012_27 (19681/62400) (100043630728189131/100000000000000000) ⟨(12616025641025641/40000000000000000),(1331975959244376821/1000000000000000000),(72311072137227061/500000000000000000),(3068439455532960359/1000000000000000000),(1385089162011969/125000000000000000)⟩ ⟨(19681/62400),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_27_check rfl (b012_27_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_44 := job12.block.steps[44]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00367475051, Lean charge ≤ 0.00367475051. -/
def b012_28 : PairBlock :=
  ⟨.square (9881/31200) (79174679487179487/250000000000000000) (1331977223016258037/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(334583333333/1000000000000), (167916666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (154503/1000000), (328149689285948367/250000000000000000), (1616770238017211/1000000000000000000), 3, 236621978, (637987538955463/3906250000000000), 20, [((334583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9881/31200), 700, (1837375253963321/500000000000000000)⟩

theorem b012_28_check : b012_28.check r 244 = true := by decide +kernel

theorem b012_28_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79174679487179487/250000000000000000):ℚ):ℝ)*ℓ + (((1331977223016258037/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9881/31200):ℚ)*ℓ)) (Real.exp (((9881/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9881/31200) (624/5) (13319772230162580372548033871/10000000000000000000000000000) (75923279139875817322043/40000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9881/31200) (624/5) (13319772230162580372548033871/10000000000000000000000000000) (75923279139875817322043/40000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_44 :=
  LocalHeight.absolute pe context job12 s12_44 b012_28 (9881/31200) (100043630728189131/100000000000000000) ⟨(79174679487179487/250000000000000000),(1331977223016258037/1000000000000000000),(310647171984830141/1000000000000000000),(3056266039185812409/1000000000000000000),(11806451112725139/500000000000000000)⟩ ⟨(9881/31200),0,(596886861990175571/500000000000000000),(1000000),(5)⟩
    b012_28_check rfl (b012_28_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_45 := job12.block.steps[45]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00172181361, Lean charge ≤ 0.00172181361. -/
def b012_29 : PairBlock :=
  ⟨.square (9821/31200) (12591025641025641/40000000000000000) (166496915748508961/125000000000000000) (100043630728189131/100000000000000000),
   ⟨(334583333333/1000000000000), (167916666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (19433/125000), (328339768301310927/250000000000000000), (1553410566229691/1000000000000000000), 3, 266772608, (81662381645620399/500000000000000000), 20, [((334583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9821/31200), 700, (215226701843681/125000000000000000)⟩

theorem b012_29_check : b012_29.check r 244 = true := by decide +kernel

theorem b012_29_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12591025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((166496915748508961/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9821/31200):ℚ)*ℓ)) (Real.exp (((9821/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9821/31200) (624/5) (332993831497017922243311179373/250000000000000000000000000000) (2056167660692585562940209/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9821/31200) (624/5) (332993831497017922243311179373/250000000000000000000000000000) (2056167660692585562940209/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_45 :=
  LocalHeight.absolute pe context job12 s12_45 b012_29 (9821/31200) (100043630728189131/100000000000000000) ⟨(12591025641025641/40000000000000000),(166496915748508961/125000000000000000),(130111412969055779/1000000000000000000),(3074335385111999403/1000000000000000000),(1000725093605881/100000000000000000)⟩ ⟨(9821/31200),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_29_check rfl (b012_29_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_46 := job12.block.steps[46]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00197141334, Lean charge ≤ 0.00197141334. -/
def b012_30 : PairBlock :=
  ⟨.square (1177617583333333333333335377/3759730000000000000000006500) (313218657545444309/1000000000000000000) (1331973674947459413/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(10031495701/31250000000), (17139672707/50000000000), (250000000000000001/250000000000000000), (21/50), (152763/1000000), (65557117144018017/50000000000000000), (347627618660661/200000000000000000), 3, 190435173, (32664982029510057/200000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (1177617583333333333333335377/3759730000000000000000006500), 700, (197141333942287/100000000000000000)⟩

theorem b012_30_check : b012_30.check r 244 = true := by decide +kernel

theorem b012_30_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((313218657545444309/1000000000000000000):ℚ):ℝ)*ℓ + (((1331973674947459413/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1177617583333333333333335377/3759730000000000000000006500):ℚ)*ℓ)) (Real.exp (((1177617583333333333333335377/3759730000000000000000006500):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1177617583333333333333335377/3759730000000000000000006500) (624/5) (332993418736864853357867880207/250000000000000000000000000000) (2193754378382214044039931/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1177617583333333333333335377/3759730000000000000000006500) (624/5) (332993418736864853357867880207/250000000000000000000000000000) (2193754378382214044039931/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_46 :=
  LocalHeight.absolute pe context job12 s12_46 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(62243711929213649/1000000000000000000),(3089122177095435057/1000000000000000000),(193339374833179/40000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(534362601288193443/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_47 := job12.block.steps[47]'(by decide +kernel)
theorem s12_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_47 :=
  LocalHeight.absolute pe context job12 s12_47 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(65622864781787649/1000000000000000000),(3089122177095435057/1000000000000000000),(5095889712563191/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(548675927096135597/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_48 := job12.block.steps[48]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00333586566, Lean charge ≤ 0.00333586566. -/
def b012_31 : PairBlock :=
  ⟨.square (19723/62400) (79018429487179487/250000000000000000) (1331976623048902909/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(335833333333/1000000000000), (168541666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (15419/100000), (82021530351497337/62500000000000000), (409489882834221/250000000000000000), 3, 227557156, (163324826426054483/1000000000000000000), 20, [((335833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19723/62400), 700, (1667932828803419/500000000000000000)⟩

theorem b012_31_check : b012_31.check r 244 = true := by decide +kernel

theorem b012_31_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((79018429487179487/250000000000000000):ℚ):ℝ)*ℓ + (((1331976623048902909/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19723/62400):ℚ)*ℓ)) (Real.exp (((19723/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19723/62400) (624/5) (166497077881112863723182496527/125000000000000000000000000000) (974039629045425605834491/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19723/62400) (624/5) (166497077881112863723182496527/125000000000000000000000000000) (974039629045425605834491/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_48 :=
  LocalHeight.absolute pe context job12 s12_48 b012_31 (19723/62400) (100043630728189131/100000000000000000) ⟨(79018429487179487/250000000000000000),(1331976623048902909/1000000000000000000),(310647171984830141/1000000000000000000),(1531057616342671873/500000000000000000),(2370332270343253/100000000000000000)⟩ ⟨(19723/62400),0,(596886861990175571/500000000000000000),(1000000),(5)⟩
    b012_31_check rfl (b012_31_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_49 := job12.block.steps[49]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.00152463385, Lean charge ≤ 0.00152463385. -/
def b012_32 : PairBlock :=
  ⟨.square (19603/62400) (12566025641025641/40000000000000000) (332993669012798713/250000000000000000) (100043630728189131/100000000000000000),
   ⟨(335833333333/1000000000000), (168541666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (9697/62500), (164139443993909367/125000000000000000), (786852002030211/500000000000000000), 3, 256584755, (163324777837588861/1000000000000000000), 20, [((335833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19603/62400), 700, (1524633851078881/1000000000000000000)⟩

theorem b012_32_check : b012_32.check r 244 = true := by decide +kernel

theorem b012_32_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12566025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((332993669012798713/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19603/62400):ℚ)*ℓ)) (Real.exp (((19603/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19603/62400) (624/5) (2663949352102389704472937989/2000000000000000000000000000) (16882632536765175687337/8000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19603/62400) (624/5) (2663949352102389704472937989/2000000000000000000000000000) (16882632536765175687337/8000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_49 :=
  LocalHeight.absolute pe context job12 s12_49 b012_32 (19603/62400) (100043630728189131/100000000000000000) ⟨(12566025641025641/40000000000000000),(332993669012798713/250000000000000000),(130111412969055779/1000000000000000000),(24064484510317447/7812500000000000),(2009159729165571/200000000000000000)⟩ ⟨(19603/62400),0,(154516906775948059/200000000000000000),(1000000),(5)⟩
    b012_32_check rfl (b012_32_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_50 := job12.block.steps[50]'(by decide +kernel)
theorem s12_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_50 :=
  LocalHeight.absolute pe context job12 s12_50 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(10684733803705023/125000000000000000),(3089122177095435057/1000000000000000000),(3318856941270729/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(313101511732429863/500000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_51 := job12.block.steps[51]'(by decide +kernel)
theorem s12_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_51 :=
  LocalHeight.absolute pe context job12 s12_51 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(45059191998531469/500000000000000000),(3089122177095435057/1000000000000000000),(6998069155476791/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(642976367772945043/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_52 := job12.block.steps[52]'(by decide +kernel)
theorem s12_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_52 :=
  LocalHeight.absolute pe context job12 s12_52 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(100168875541329657/1000000000000000000),(3089122177095435057/1000000000000000000),(311141273144631/40000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(169470738217837167/250000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_53 := job12.block.steps[53]'(by decide +kernel)
theorem s12_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_53 :=
  LocalHeight.absolute pe context job12 s12_53 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(55670126239399743/500000000000000000),(3089122177095435057/1000000000000000000),(4323017968566097/500000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(357342291898861667/500000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_54 := job12.block.steps[54]'(by decide +kernel)
theorem s12_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_54 :=
  LocalHeight.absolute pe context job12 s12_54 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(4695392422287153/40000000000000000),(3089122177095435057/1000000000000000000),(2278855283591337/250000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(366913988414626391/500000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_55 := job12.block.steps[55]'(by decide +kernel)
theorem s12_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_55 :=
  LocalHeight.absolute pe context job12 s12_55 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(61878761017577557/500000000000000000),(3089122177095435057/1000000000000000000),(2402572203637951/250000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(150696828163212939/200000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_56 := job12.block.steps[56]'(by decide +kernel)
theorem s12_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_56 :=
  LocalHeight.absolute pe context job12 s12_56 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(17194954115087711/125000000000000000),(3089122177095435057/1000000000000000000),(427283216357917/40000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(794390089463591661/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_57 := job12.block.steps[57]'(by decide +kernel)
theorem s12_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_57 :=
  LocalHeight.absolute pe context job12 s12_57 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(9556314385027311/62500000000000000),(3089122177095435057/1000000000000000000),(2374680804398919/200000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(837516783770001163/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_58 := job12.block.steps[58]'(by decide +kernel)
theorem s12_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_58 :=
  LocalHeight.absolute pe context job12 s12_58 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(20150235494119639/125000000000000000),(3089122177095435057/1000000000000000000),(12518000011326261/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(214987583658454361/250000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_59 := job12.block.steps[59]'(by decide +kernel)
theorem s12_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_59 :=
  LocalHeight.absolute pe context job12 s12_59 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(169953383327213981/1000000000000000000),(3089122177095435057/1000000000000000000),(659879525674729/50000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(220746196484553101/250000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_60 := job12.block.steps[60]'(by decide +kernel)
theorem s12_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_60 :=
  LocalHeight.absolute pe context job12 s12_60 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(94453753758425257/500000000000000000),(3089122177095435057/1000000000000000000),(14669457473125091/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(930921203380279451/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_61 := job12.block.steps[61]'(by decide +kernel)
theorem s12_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_61 :=
  LocalHeight.absolute pe context job12 s12_61 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(209975498560814259/1000000000000000000),(3089122177095435057/1000000000000000000),(1630547502862663/100000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(49073002202533401/50000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_62 := job12.block.steps[62]'(by decide +kernel)
theorem s12_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_62 :=
  LocalHeight.absolute pe context job12 s12_62 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(44274974362759987/200000000000000000),(3089122177095435057/1000000000000000000),(17190684003923903/1000000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(201549845845924999/200000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_63 := job12.block.steps[63]'(by decide +kernel)
theorem s12_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_63 :=
  LocalHeight.absolute pe context job12 s12_63 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(58348276592355279/250000000000000000),(3089122177095435057/1000000000000000000),(906197507291071/50000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(1034742591070243209/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_64 := job12.block.steps[64]'(by decide +kernel)
theorem s12_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_64 :=
  LocalHeight.absolute pe context job12 s12_64 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(259422372963154747/1000000000000000000),(3089122177095435057/1000000000000000000),(805809259310827/40000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(27272944942206071/25000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_65 := job12.block.steps[65]'(by decide +kernel)
theorem s12_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_65 :=
  LocalHeight.absolute pe context job12 s12_65 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(288354564711563923/1000000000000000000),(3089122177095435057/1000000000000000000),(2798992136297487/125000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(575071351843183297/500000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_66 := job12.block.steps[66]'(by decide +kernel)
theorem s12_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_66 :=
  LocalHeight.absolute pe context job12 s12_66 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(152004532046529361/500000000000000000),(3089122177095435057/1000000000000000000),(2360757439330401/100000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(236190037520096233/200000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_67 := job12.block.steps[67]'(by decide +kernel)
theorem s12_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_67 :=
  LocalHeight.absolute pe context job12 s12_67 b012_30 (1177617583333333333333335377/3759730000000000000000006500) (100043630728189131/100000000000000000) ⟨(313218657545444309/1000000000000000000),(1331973674947459413/1000000000000000000),(320513431591364343/1000000000000000000),(3089122177095435057/1000000000000000000),(622230187685303/25000000000000000)⟩ ⟨(1177617583333333333333335377/3759730000000000000000006500),0,(1212582874389053337/1000000000000000000),(1000000),(5)⟩
    b012_30_check rfl (b012_30_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_68 := job12.block.steps[68]'(by decide +kernel)
/-- plan block 12 (absolute), plan cells all; engine pair fee 0.000846574483, Lean charge ≤ 0.000846574483. -/
def b012_33 : PairBlock :=
  ⟨.square (2340774666666666666666670729/7519460000000000000000013000) (155647790311183693/500000000000000000) (665985741205513459/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(10031495701/31250000000), (17139672707/50000000000), (250000000000000001/250000000000000000), (21/50), (38431/250000), (327989933604267141/250000000000000000), (1670022131910953/1000000000000000000), 3, 214700630, (20415606518051763/125000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (2340774666666666666666670729/7519460000000000000000013000), 700, (211643620818151/250000000000000000)⟩

theorem b012_33_check : b012_33.check r 244 = true := by decide +kernel

theorem b012_33_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((155647790311183693/500000000000000000):ℚ):ℝ)*ℓ + (((665985741205513459/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2340774666666666666666670729/7519460000000000000000013000):ℚ)*ℓ)) (Real.exp (((2340774666666666666666670729/7519460000000000000000013000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (2340774666666666666666670729/7519460000000000000000013000) (624/5) (332992870602756729688295745099/250000000000000000000000000000) (2376465747756770568084967/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (2340774666666666666666670729/7519460000000000000000013000) (624/5) (332992870602756729688295745099/250000000000000000000000000000) (2376465747756770568084967/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s12_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_68 :=
  LocalHeight.absolute pe context job12 s12_68 b012_33 (2340774666666666666666670729/7519460000000000000000013000) (100043630728189131/100000000000000000) ⟨(155647790311183693/500000000000000000),(665985741205513459/500000000000000000),(134243795600848651/1000000000000000000),(3107583313232263811/1000000000000000000),(10549494377677719/1000000000000000000)⟩ ⟨(2340774666666666666666670729/7519460000000000000000013000),0,(392378704599399457/500000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s12_69 := job12.block.steps[69]'(by decide +kernel)
theorem s12_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_69 :=
  LocalHeight.absolute pe context job12 s12_69 b012_33 (2340774666666666666666670729/7519460000000000000000013000) (100043630728189131/100000000000000000) ⟨(155647790311183693/500000000000000000),(665985741205513459/500000000000000000),(72311072137227061/500000000000000000),(3107583313232263811/1000000000000000000),(11365072710305613/1000000000000000000)⟩ ⟨(2340774666666666666666670729/7519460000000000000000013000),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b012_33_check rfl (b012_33_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job12.block.steps, PrimeHeightJob r job12 s := by
  intro s hs
  change s∈[s12_0,s12_1,s12_2,s12_3,s12_4,s12_5,s12_6,s12_7,s12_8,s12_9,s12_10,s12_11,s12_12,s12_13,s12_14,s12_15,s12_16,s12_17,s12_18,s12_19,s12_20,s12_21,s12_22,s12_23,s12_24,s12_25,s12_26,s12_27,s12_28,s12_29,s12_30,s12_31,s12_32,s12_33,s12_34,s12_35,s12_36,s12_37,s12_38,s12_39,s12_40,s12_41,s12_42,s12_43,s12_44,s12_45,s12_46,s12_47,s12_48,s12_49,s12_50,s12_51,s12_52,s12_53,s12_54,s12_55,s12_56,s12_57,s12_58,s12_59,s12_60,s12_61,s12_62,s12_63,s12_64,s12_65,s12_66,s12_67,s12_68,s12_69] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s12_0_paid pe
  · exact s12_1_paid pe
  · exact s12_2_paid pe
  · exact s12_3_paid pe
  · exact s12_4_paid pe
  · exact s12_5_paid pe
  · exact s12_6_paid pe
  · exact s12_7_paid pe
  · exact s12_8_paid pe
  · exact s12_9_paid pe
  · exact s12_10_paid pe
  · exact s12_11_paid pe
  · exact s12_12_paid pe
  · exact s12_13_paid pe
  · exact s12_14_paid pe
  · exact s12_15_paid pe
  · exact s12_16_paid pe
  · exact s12_17_paid pe
  · exact s12_18_paid pe
  · exact s12_19_paid pe
  · exact s12_20_paid pe
  · exact s12_21_paid pe
  · exact s12_22_paid pe
  · exact s12_23_paid pe
  · exact s12_24_paid pe
  · exact s12_25_paid pe
  · exact s12_26_paid pe
  · exact s12_27_paid pe
  · exact s12_28_paid pe
  · exact s12_29_paid pe
  · exact s12_30_paid pe
  · exact s12_31_paid pe
  · exact s12_32_paid pe
  · exact s12_33_paid pe
  · exact s12_34_paid pe
  · exact s12_35_paid pe
  · exact s12_36_paid pe
  · exact s12_37_paid pe
  · exact s12_38_paid pe
  · exact s12_39_paid pe
  · exact s12_40_paid pe
  · exact s12_41_paid pe
  · exact s12_42_paid pe
  · exact s12_43_paid pe
  · exact s12_44_paid pe
  · exact s12_45_paid pe
  · exact s12_46_paid pe
  · exact s12_47_paid pe
  · exact s12_48_paid pe
  · exact s12_49_paid pe
  · exact s12_50_paid pe
  · exact s12_51_paid pe
  · exact s12_52_paid pe
  · exact s12_53_paid pe
  · exact s12_54_paid pe
  · exact s12_55_paid pe
  · exact s12_56_paid pe
  · exact s12_57_paid pe
  · exact s12_58_paid pe
  · exact s12_59_paid pe
  · exact s12_60_paid pe
  · exact s12_61_paid pe
  · exact s12_62_paid pe
  · exact s12_63_paid pe
  · exact s12_64_paid pe
  · exact s12_65_paid pe
  · exact s12_66_paid pe
  · exact s12_67_paid pe
  · exact s12_68_paid pe
  · exact s12_69_paid pe
#print axioms paid12
def s13_0 := job13.block.steps[0]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00155588525, Lean charge ≤ 0.00155588525. -/
def b013_34 : PairBlock :=
  ⟨.square (49679822833333333333333419577/160415146666666666666666944000) (61939067308357249/200000000000000000) (665984759687930441/500000000000000000) (100043630728189131/100000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (74539/500000), (163460856941312907/125000000000000000), (1013047686229031/500000000000000000), 3, 120232076, (81662604905025863/500000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49679822833333333333333419577/160415146666666666666666944000), 700, (77794262261457/50000000000000000)⟩

theorem b013_34_check : b013_34.check r 244 = true := by decide +kernel

theorem b013_34_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((61939067308357249/200000000000000000):ℚ):ℝ)*ℓ + (((665984759687930441/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49679822833333333333333419577/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49679822833333333333333419577/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49679822833333333333333419577/160415146666666666666666944000) (624/5) (166496189921982610291247257713/125000000000000000000000000000) (1270026005796569584247429/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49679822833333333333333419577/160415146666666666666666944000) (624/5) (166496189921982610291247257713/125000000000000000000000000000) (1270026005796569584247429/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  LocalHeight.absolute pe context job13 s13_0 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(66236718852205231/1000000000000000000),(78077859331311133/25000000000000000),(657164514238931/125000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(551236185391381997/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  LocalHeight.absolute pe context job13 s13_1 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(1396652966253281/20000000000000000),(78077859331311133/25000000000000000),(43302585032941/7812500000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(283000741761712361/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  LocalHeight.absolute pe context job13 s13_2 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(18405949354320499/250000000000000000),(78077859331311133/25000000000000000),(2921820277608317/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(581162281868816671/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000761100646, Lean charge ≤ 0.000761100646. -/
def b013_35 : PairBlock :=
  ⟨.square (1293/4160) (77704326923076923/250000000000000000) (1331970909338624199/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(342793454139/1000000000000), (11/32), (1000000000000000001/1000000000000000000), (21/50), (30697/200000), (32793987307159263/25000000000000000), (168670897613579/100000000000000000), 3, 208391274, (163324865926522137/1000000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1293/4160), 700, (951375808061/1250000000000000)⟩

theorem b013_35_check : b013_35.check r 244 = true := by decide +kernel

theorem b013_35_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((77704326923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1331970909338624199/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1293/4160):ℚ)*ℓ)) (Real.exp (((1293/4160):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1293/4160) (624/5) (83248181833664012494302902169/62500000000000000000000000000) (606055445329168565699277/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1293/4160) (624/5) (83248181833664012494302902169/62500000000000000000000000000) (606055445329168565699277/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  LocalHeight.absolute pe context job13 s13_3 b013_35 (1293/4160) (100043630728189131/100000000000000000) ⟨(77704326923076923/250000000000000000),(1331970909338624199/1000000000000000000),(72311072137227061/500000000000000000),(311220894897326773/100000000000000000),(712432078895807/62500000000000000)⟩ ⟨(1293/4160),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b013_35_check rfl (b013_35_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.0015939207, Lean charge ≤ 0.0015939207. -/
def b013_36 : PairBlock :=
  ⟨.square (1623/5200) (62423076923076923/200000000000000000) (266394487714682639/200000000000000000) (100043630728189131/100000000000000000),
   ⟨(11/32), (69/200), (1000000000000000001/1000000000000000000), (21/50), (152211/1000000), (163832230347745119/125000000000000000), (889256550751627/500000000000000000), 3, 177757851, (40831236687182659/250000000000000000), 20, [((11/64), (-346573590279972143/500000000000000000))]⟩,
   (1623/5200), 700, (159392069513261/100000000000000000)⟩

theorem b013_36_check : b013_36.check r 244 = true := by decide +kernel

theorem b013_36_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((62423076923076923/200000000000000000):ℚ):ℝ)*ℓ + (((266394487714682639/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1623/5200):ℚ)*ℓ)) (Real.exp (((1623/5200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1623/5200) (624/5) (332993109643353298804283193657/250000000000000000000000000000) (2296785548900398572268781/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1623/5200) (624/5) (332993109643353298804283193657/250000000000000000000000000000) (2296785548900398572268781/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  LocalHeight.absolute pe context job13 s13_4 b013_36 (1623/5200) (100043630728189131/100000000000000000) ⟨(62423076923076923/200000000000000000),(266394487714682639/200000000000000000),(310647171984830141/1000000000000000000),(309968645089513057/100000000000000000),(24288237109958137/1000000000000000000)⟩ ⟨(1623/5200),0,(596886861990175571/500000000000000000),(1000000),(5)⟩
    b013_36_check rfl (b013_36_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_5 := job13.block.steps[5]'(by decide +kernel)
theorem s13_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_5 :=
  LocalHeight.absolute pe context job13 s13_5 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(95899583736537283/1000000000000000000),(78077859331311133/25000000000000000),(3805852974242791/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(132655930416362241/200000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_6 := job13.block.steps[6]'(by decide +kernel)
theorem s13_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_6 :=
  LocalHeight.absolute pe context job13 s13_6 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(12638235295417119/125000000000000000),(78077859331311133/25000000000000000),(8024938338900067/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(170261530818526071/250000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_7 := job13.block.steps[7]'(by decide +kernel)
theorem s13_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_7 :=
  LocalHeight.absolute pe context job13 s13_7 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(112381759389732161/1000000000000000000),(78077859331311133/25000000000000000),(8919923039480201/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(718019479760513113/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_8 := job13.block.steps[8]'(by decide +kernel)
theorem s13_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_8 :=
  LocalHeight.absolute pe context job13 s13_8 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(24983036690477317/200000000000000000),(78077859331311133/25000000000000000),(9914721293815603/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(378500042579392919/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_9 := job13.block.steps[9]'(by decide +kernel)
theorem s13_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_9 :=
  LocalHeight.absolute pe context job13 s13_9 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(131696711825453031/1000000000000000000),(78077859331311133/25000000000000000),(1306622778926449/125000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(388638466216635829/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_10 := job13.block.steps[10]'(by decide +kernel)
theorem s13_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_10 :=
  LocalHeight.absolute pe context job13 s13_10 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(69423201512758341/500000000000000000),(78077859331311133/25000000000000000),(11020464851428693/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(199524227783326559/250000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_11 := job13.block.steps[11]'(by decide +kernel)
theorem s13_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_11 :=
  LocalHeight.absolute pe context job13 s13_11 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(2411426685230639/15625000000000000),(78077859331311133/25000000000000000),(1531190866874533/125000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(841424845318106091/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_12 := job13.block.steps[12]'(by decide +kernel)
theorem s13_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_12 :=
  LocalHeight.absolute pe context job13 s13_12 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(4288579333917597/25000000000000000),(78077859331311133/25000000000000000),(1361566069617711/100000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(887105012489319273/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_13 := job13.block.steps[13]'(by decide +kernel)
theorem s13_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_13 :=
  LocalHeight.absolute pe context job13 s13_13 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(45214022912980669/250000000000000000),(78077859331311133/25000000000000000),(897177635585963/62500000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(455433411681350389/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_14 := job13.block.steps[14]'(by decide +kernel)
theorem s13_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_14 :=
  LocalHeight.absolute pe context job13 s13_14 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(190674599563308099/1000000000000000000),(78077859331311133/25000000000000000),(15134153112785387/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(935265113173787699/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_15 := job13.block.steps[15]'(by decide +kernel)
theorem s13_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_15 :=
  LocalHeight.absolute pe context job13 s13_15 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(211939666307957309/1000000000000000000),(78077859331311133/25000000000000000),(8410998024706221/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(493019890320205769/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_16 := job13.block.steps[16]'(by decide +kernel)
theorem s13_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_16 :=
  LocalHeight.absolute pe context job13 s13_16 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(235576328769550687/1000000000000000000),(78077859331311133/25000000000000000),(2337259549457261/125000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(519785478636112807/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_17 := job13.block.steps[17]'(by decide +kernel)
theorem s13_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_17 :=
  LocalHeight.absolute pe context job13 s13_17 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(31045693391115289/125000000000000000),(78077859331311133/25000000000000000),(19713177459391079/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1067416689320166447/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_18 := job13.block.steps[18]'(by decide +kernel)
theorem s13_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_18 :=
  LocalHeight.absolute pe context job13 s13_18 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(261849080180682631/1000000000000000000),(78077859331311133/25000000000000000),(5195846852402477/250000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(1096008291371363513/1000000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_19 := job13.block.steps[19]'(by decide +kernel)
theorem s13_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_19 :=
  LocalHeight.absolute pe context job13 s13_19 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(72762977873874453/250000000000000000),(78077859331311133/25000000000000000),(23101263631495017/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(231101911101238347/200000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_20 := job13.block.steps[20]'(by decide +kernel)
theorem s13_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_20 :=
  LocalHeight.absolute pe context job13 s13_20 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(64702320227155401/200000000000000000),(78077859331311133/25000000000000000),(12838820998088949/500000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(304560271892529531/250000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_21 := job13.block.steps[21]'(by decide +kernel)
theorem s13_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_21 :=
  LocalHeight.absolute pe context job13 s13_21 b013_34 (49679822833333333333333419577/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(61939067308357249/200000000000000000),(665984759687930441/500000000000000000),(170537371556633309/500000000000000000),(78077859331311133/25000000000000000),(27071657142598403/1000000000000000000)⟩ ⟨(49679822833333333333333419577/160415146666666666666666944000),0,(625436320335454933/500000000000000000),(1000000),(5)⟩
    b013_34_check rfl (b013_34_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_22 := job13.block.steps[22]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.00063348151, Lean charge ≤ 0.00063348151. -/
def b013_37 : PairBlock :=
  ⟨.square (49371332166666666666666752377/160415146666666666666666944000) (153886129809354661/500000000000000000) (166495872591756929/125000000000000000) (100043630728189131/100000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (150039/1000000), (163579958036932953/125000000000000000), (973347321022349/500000000000000000), 3, 135552177, (20415639742379563/125000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49371332166666666666666752377/160415146666666666666666944000), 700, (633481510322441/1000000000000000000)⟩

theorem b013_37_check : b013_37.check r 244 = true := by decide +kernel

theorem b013_37_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((153886129809354661/500000000000000000):ℚ):ℝ)*ℓ + (((166495872591756929/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49371332166666666666666752377/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49371332166666666666666752377/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49371332166666666666666752377/160415146666666666666666944000) (624/5) (166495872591756929082784346691/125000000000000000000000000000) (1375802747690305738551103/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49371332166666666666666752377/160415146666666666666666944000) (624/5) (166495872591756929082784346691/125000000000000000000000000000) (1375802747690305738551103/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_22 :=
  LocalHeight.absolute pe context job13 s13_22 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(135499548464304209/1000000000000000000),(157099264964890411/50000000000000000),(2721277250688931/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(788419282387387451/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_23 := job13.block.steps[23]'(by decide +kernel)
theorem s13_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_23 :=
  LocalHeight.absolute pe context job13 s13_23 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(75305596949394969/500000000000000000),(157099264964890411/50000000000000000),(6049537733534929/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(415610913583533867/500000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_24 := job13.block.steps[24]'(by decide +kernel)
theorem s13_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_24 :=
  LocalHeight.absolute pe context job13 s13_24 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(83704086045698767/500000000000000000),(157099264964890411/50000000000000000),(13448430063565881/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(876348082034188977/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_25 := job13.block.steps[25]'(by decide +kernel)
theorem s13_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_25 :=
  LocalHeight.absolute pe context job13 s13_25 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(176496605038812081/1000000000000000000),(157099264964890411/50000000000000000),(14178532742268943/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1439714815999127/1600000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_26 := job13.block.steps[26]'(by decide +kernel)
theorem s13_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_26 :=
  LocalHeight.absolute pe context job13 s13_26 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(93039220251503957/500000000000000000),(157099264964890411/50000000000000000),(14948272011929451/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(923924199034108967/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_27 := job13.block.steps[27]'(by decide +kernel)
theorem s13_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_27 :=
  LocalHeight.absolute pe context job13 s13_27 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(206830918631186179/1000000000000000000),(157099264964890411/50000000000000000),(4153846119704341/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(974083178888633539/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_28 := job13.block.steps[28]'(by decide +kernel)
theorem s13_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_28 :=
  LocalHeight.absolute pe context job13 s13_28 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(229897825810340693/1000000000000000000),(157099264964890411/50000000000000000),(9234211190383973/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1026965242804249707/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_29 := job13.block.steps[29]'(by decide +kernel)
theorem s13_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_29 :=
  LocalHeight.absolute pe context job13 s13_29 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(121189381779930367/500000000000000000),(157099264964890411/50000000000000000),(4867763935754509/250000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1054473320798955779/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_30 := job13.block.steps[30]'(by decide +kernel)
theorem s13_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_30 :=
  LocalHeight.absolute pe context job13 s13_30 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(63884319934012661/250000000000000000),(157099264964890411/50000000000000000),(10264060565955909/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1082718224465479711/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_31 := job13.block.steps[31]'(by decide +kernel)
theorem s13_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_31 :=
  LocalHeight.absolute pe context job13 s13_31 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(142018092395468553/500000000000000000),(157099264964890411/50000000000000000),(2281752867236091/100000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(1141497983309187293/1000000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_32 := job13.block.steps[32]'(by decide +kernel)
theorem s13_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_32 :=
  LocalHeight.absolute pe context job13 s13_32 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(315713442492319441/1000000000000000000),(157099264964890411/50000000000000000),(12681131686831687/500000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(150433605029394899/125000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_33 := job13.block.steps[33]'(by decide +kernel)
theorem s13_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_33 :=
  LocalHeight.absolute pe context job13 s13_33 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(332853229737128073/1000000000000000000),(157099264964890411/50000000000000000),(26739156909902231/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(154463088372836713/125000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_34 := job13.block.steps[34]'(by decide +kernel)
theorem s13_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_34 :=
  LocalHeight.absolute pe context job13 s13_34 b013_37 (49371332166666666666666752377/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(153886129809354661/500000000000000000),(166495872591756929/125000000000000000),(350923519986427721/1000000000000000000),(157099264964890411/50000000000000000),(28190800707275313/1000000000000000000)⟩ ⟨(49371332166666666666666752377/160415146666666666666666944000),0,(50752161478840249/40000000000000000),(1000000),(5)⟩
    b013_37_check rfl (b013_37_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s13_35 := job13.block.steps[35]'(by decide +kernel)
/-- plan block 13 (absolute), plan cells all; engine pair fee 0.000187782575, Lean charge ≤ 0.000187782575. -/
def b013_38 : PairBlock :=
  ⟨.square (49062841500000000000000085177/160415146666666666666666944000) (305849182695632399/1000000000000000000) (133196423065621813/100000000000000000) (100043630728189131/100000000000000000),
   ⟨(342793454139/1000000000000), (176843124997/500000000000), (1000000000000000001/1000000000000000000), (21/50), (151001/1000000), (327389016771919329/250000000000000000), (1870327742693557/1000000000000000000), 3, 152843457, (163325036371480581/1000000000000000000), 20, [((342793454139/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (49062841500000000000000085177/160415146666666666666666944000), 700, (11736410962979/62500000000000000)⟩

theorem b013_38_check : b013_38.check r 244 = true := by decide +kernel

theorem b013_38_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((305849182695632399/1000000000000000000):ℚ):ℝ)*ℓ + (((133196423065621813/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((49062841500000000000000085177/160415146666666666666666944000):ℚ)*ℓ)) (Real.exp (((49062841500000000000000085177/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (49062841500000000000000085177/160415146666666666666666944000) (624/5) (16649552883202726625363803641/12500000000000000000000000000) (149038932424458212065453/50000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (49062841500000000000000085177/160415146666666666666666944000) (624/5) (16649552883202726625363803641/12500000000000000000000000000) (149038932424458212065453/50000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s13_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_35 :=
  LocalHeight.absolute pe context job13 s13_35 b013_38 (49062841500000000000000085177/160415146666666666666666944000) (100043630728189131/100000000000000000) ⟨(305849182695632399/1000000000000000000),(133196423065621813/100000000000000000),(72311072137227061/500000000000000000),(1580542838755837229/500000000000000000),(2351911972871147/200000000000000000)⟩ ⟨(49062841500000000000000085177/160415146666666666666666944000),0,(162905484997257429/200000000000000000),(1000000),(5)⟩
    b013_38_check rfl (b013_38_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job13.block.steps, PrimeHeightJob r job13 s := by
  intro s hs
  change s∈[s13_0,s13_1,s13_2,s13_3,s13_4,s13_5,s13_6,s13_7,s13_8,s13_9,s13_10,s13_11,s13_12,s13_13,s13_14,s13_15,s13_16,s13_17,s13_18,s13_19,s13_20,s13_21,s13_22,s13_23,s13_24,s13_25,s13_26,s13_27,s13_28,s13_29,s13_30,s13_31,s13_32,s13_33,s13_34,s13_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_0_paid pe
  · exact s13_1_paid pe
  · exact s13_2_paid pe
  · exact s13_3_paid pe
  · exact s13_4_paid pe
  · exact s13_5_paid pe
  · exact s13_6_paid pe
  · exact s13_7_paid pe
  · exact s13_8_paid pe
  · exact s13_9_paid pe
  · exact s13_10_paid pe
  · exact s13_11_paid pe
  · exact s13_12_paid pe
  · exact s13_13_paid pe
  · exact s13_14_paid pe
  · exact s13_15_paid pe
  · exact s13_16_paid pe
  · exact s13_17_paid pe
  · exact s13_18_paid pe
  · exact s13_19_paid pe
  · exact s13_20_paid pe
  · exact s13_21_paid pe
  · exact s13_22_paid pe
  · exact s13_23_paid pe
  · exact s13_24_paid pe
  · exact s13_25_paid pe
  · exact s13_26_paid pe
  · exact s13_27_paid pe
  · exact s13_28_paid pe
  · exact s13_29_paid pe
  · exact s13_30_paid pe
  · exact s13_31_paid pe
  · exact s13_32_paid pe
  · exact s13_33_paid pe
  · exact s13_34_paid pe
  · exact s13_35_paid pe
#print axioms paid13
end
end ClosedCusp.Dyadic240.Exec
