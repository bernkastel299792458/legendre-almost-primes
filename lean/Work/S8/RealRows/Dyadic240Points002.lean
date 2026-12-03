import S8.RealRows.Dyadic240Plan
import S8.RealRows.Funded240
import RowWheel
import S9High.Substep
import S8.RealRows.ActualCoupon240J2K0End3MixedD2
import S8.RealRows.ActualCoupon240J2K4End7MixedD2
import S8.RealRows.Dyadic240Prices000
import S8.RealRows.ActualCoupon240J3K4End7MixedD2
import S8.RealRows.ActualCoupon240J4K8End11MixedD2
import S8.RealRows.ActualCoupon240J4K28End31MixedD2
import S8.RealRows.ActualCoupon240J4K48End51MixedD2
import S8.RealRows.ActualCoupon240J5K20End23MixedD2
import S8.RealRows.Dyadic240Prices001
import S8.RealRows.ActualCoupon240J5K40End43MixedD2
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s2_0 := job2.block.steps[0]'(by decide +kernel)
theorem s2_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_0 :=
  S8FlexTree.price_substep r job2 _ s2_0 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K0End3MixedD2.paid pe)
def s2_1 := job2.block.steps[1]'(by decide +kernel)
theorem s2_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_1 :=
  S8FlexTree.price_substep r job2 _ s2_1 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K0End3MixedD2.paid pe)
def s2_2 := job2.block.steps[2]'(by decide +kernel)
theorem s2_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_2 :=
  S8FlexTree.price_substep r job2 _ s2_2 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K0End3MixedD2.paid pe)
def s2_3 := job2.block.steps[3]'(by decide +kernel)
theorem s2_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_3 :=
  S8FlexTree.price_substep r job2 _ s2_3 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K0End3MixedD2.paid pe)
def s2_4 := job2.block.steps[4]'(by decide +kernel)
theorem s2_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_4 :=
  S8FlexTree.price_substep r job2 _ s2_4 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K4End7MixedD2.paid pe)
def s2_5 := job2.block.steps[5]'(by decide +kernel)
theorem s2_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_5 :=
  S8FlexTree.price_substep r job2 _ s2_5 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K4End7MixedD2.paid pe)
def s2_6 := job2.block.steps[6]'(by decide +kernel)
theorem s2_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_6 :=
  S8FlexTree.price_substep r job2 _ s2_6 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K4End7MixedD2.paid pe)
def s2_7 := job2.block.steps[7]'(by decide +kernel)
theorem s2_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_7 :=
  S8FlexTree.price_substep r job2 _ s2_7 context.adm context.deg (by decide +kernel) (ActualCoupon240J2K4End7MixedD2.paid pe)
def s2_8 := job2.block.steps[8]'(by decide +kernel)
theorem s2_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job2 s2_8 :=
  S8FlexTree.price_substep r job2 _ s2_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ2K8End8D2.paid pe)
theorem paid2 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job2.block.steps, PrimeHeightJob r job2 s := by
  intro s hs
  change s∈[s2_0,s2_1,s2_2,s2_3,s2_4,s2_5,s2_6,s2_7,s2_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s2_0_paid pe
  · exact s2_1_paid pe
  · exact s2_2_paid pe
  · exact s2_3_paid pe
  · exact s2_4_paid pe
  · exact s2_5_paid pe
  · exact s2_6_paid pe
  · exact s2_7_paid pe
  · exact s2_8_paid pe
#print axioms paid2
def s3_0 := job3.block.steps[0]'(by decide +kernel)
theorem s3_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_0 :=
  S8FlexTree.price_substep r job3 _ s3_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K0End3D2.paid pe)
def s3_1 := job3.block.steps[1]'(by decide +kernel)
theorem s3_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_1 :=
  S8FlexTree.price_substep r job3 _ s3_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K0End3D2.paid pe)
def s3_2 := job3.block.steps[2]'(by decide +kernel)
theorem s3_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_2 :=
  S8FlexTree.price_substep r job3 _ s3_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K0End3D2.paid pe)
def s3_3 := job3.block.steps[3]'(by decide +kernel)
theorem s3_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_3 :=
  S8FlexTree.price_substep r job3 _ s3_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K0End3D2.paid pe)
def s3_4 := job3.block.steps[4]'(by decide +kernel)
theorem s3_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_4 :=
  S8FlexTree.price_substep r job3 _ s3_4 context.adm context.deg (by decide +kernel) (ActualCoupon240J3K4End7MixedD2.paid pe)
def s3_5 := job3.block.steps[5]'(by decide +kernel)
theorem s3_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_5 :=
  S8FlexTree.price_substep r job3 _ s3_5 context.adm context.deg (by decide +kernel) (ActualCoupon240J3K4End7MixedD2.paid pe)
def s3_6 := job3.block.steps[6]'(by decide +kernel)
theorem s3_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_6 :=
  S8FlexTree.price_substep r job3 _ s3_6 context.adm context.deg (by decide +kernel) (ActualCoupon240J3K4End7MixedD2.paid pe)
def s3_7 := job3.block.steps[7]'(by decide +kernel)
theorem s3_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_7 :=
  S8FlexTree.price_substep r job3 _ s3_7 context.adm context.deg (by decide +kernel) (ActualCoupon240J3K4End7MixedD2.paid pe)
def s3_8 := job3.block.steps[8]'(by decide +kernel)
theorem s3_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_8 :=
  S8FlexTree.price_substep r job3 _ s3_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K8End9D2.paid pe)
def s3_9 := job3.block.steps[9]'(by decide +kernel)
theorem s3_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job3 s3_9 :=
  S8FlexTree.price_substep r job3 _ s3_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ3K8End9D2.paid pe)
theorem paid3 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job3.block.steps, PrimeHeightJob r job3 s := by
  intro s hs
  change s∈[s3_0,s3_1,s3_2,s3_3,s3_4,s3_5,s3_6,s3_7,s3_8,s3_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s3_0_paid pe
  · exact s3_1_paid pe
  · exact s3_2_paid pe
  · exact s3_3_paid pe
  · exact s3_4_paid pe
  · exact s3_5_paid pe
  · exact s3_6_paid pe
  · exact s3_7_paid pe
  · exact s3_8_paid pe
  · exact s3_9_paid pe
#print axioms paid3
def s4_0 := job4.block.steps[0]'(by decide +kernel)
theorem s4_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_0 :=
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K0End3D2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K0End3D2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K0End3D2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K0End3D2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K4End7D2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K4End7D2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K4End7D2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K4End7D2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K8End11MixedD2.paid pe)
def s4_9 := job4.block.steps[9]'(by decide +kernel)
theorem s4_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_9 :=
  S8FlexTree.price_substep r job4 _ s4_9 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K8End11MixedD2.paid pe)
def s4_10 := job4.block.steps[10]'(by decide +kernel)
theorem s4_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_10 :=
  S8FlexTree.price_substep r job4 _ s4_10 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K8End11MixedD2.paid pe)
def s4_11 := job4.block.steps[11]'(by decide +kernel)
theorem s4_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_11 :=
  S8FlexTree.price_substep r job4 _ s4_11 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K8End11MixedD2.paid pe)
def s4_12 := job4.block.steps[12]'(by decide +kernel)
theorem s4_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_12 :=
  S8FlexTree.price_substep r job4 _ s4_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K12End15D2.paid pe)
def s4_13 := job4.block.steps[13]'(by decide +kernel)
theorem s4_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_13 :=
  S8FlexTree.price_substep r job4 _ s4_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K12End15D2.paid pe)
def s4_14 := job4.block.steps[14]'(by decide +kernel)
theorem s4_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_14 :=
  S8FlexTree.price_substep r job4 _ s4_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K12End15D2.paid pe)
def s4_15 := job4.block.steps[15]'(by decide +kernel)
theorem s4_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_15 :=
  S8FlexTree.price_substep r job4 _ s4_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K12End15D2.paid pe)
def s4_16 := job4.block.steps[16]'(by decide +kernel)
theorem s4_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_16 :=
  S8FlexTree.price_substep r job4 _ s4_16 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K16End19D2.paid pe)
def s4_17 := job4.block.steps[17]'(by decide +kernel)
theorem s4_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_17 :=
  S8FlexTree.price_substep r job4 _ s4_17 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K16End19D2.paid pe)
def s4_18 := job4.block.steps[18]'(by decide +kernel)
theorem s4_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_18 :=
  S8FlexTree.price_substep r job4 _ s4_18 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K16End19D2.paid pe)
def s4_19 := job4.block.steps[19]'(by decide +kernel)
theorem s4_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_19 :=
  S8FlexTree.price_substep r job4 _ s4_19 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K16End19D2.paid pe)
def s4_20 := job4.block.steps[20]'(by decide +kernel)
theorem s4_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_20 :=
  S8FlexTree.price_substep r job4 _ s4_20 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K20End23D2.paid pe)
def s4_21 := job4.block.steps[21]'(by decide +kernel)
theorem s4_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_21 :=
  S8FlexTree.price_substep r job4 _ s4_21 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K20End23D2.paid pe)
def s4_22 := job4.block.steps[22]'(by decide +kernel)
theorem s4_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_22 :=
  S8FlexTree.price_substep r job4 _ s4_22 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K20End23D2.paid pe)
def s4_23 := job4.block.steps[23]'(by decide +kernel)
theorem s4_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_23 :=
  S8FlexTree.price_substep r job4 _ s4_23 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K20End23D2.paid pe)
def s4_24 := job4.block.steps[24]'(by decide +kernel)
theorem s4_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_24 :=
  S8FlexTree.price_substep r job4 _ s4_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K24End27D2.paid pe)
def s4_25 := job4.block.steps[25]'(by decide +kernel)
theorem s4_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_25 :=
  S8FlexTree.price_substep r job4 _ s4_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K24End27D2.paid pe)
def s4_26 := job4.block.steps[26]'(by decide +kernel)
theorem s4_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_26 :=
  S8FlexTree.price_substep r job4 _ s4_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K24End27D2.paid pe)
def s4_27 := job4.block.steps[27]'(by decide +kernel)
theorem s4_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_27 :=
  S8FlexTree.price_substep r job4 _ s4_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K24End27D2.paid pe)
def s4_28 := job4.block.steps[28]'(by decide +kernel)
theorem s4_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_28 :=
  S8FlexTree.price_substep r job4 _ s4_28 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K28End31MixedD2.paid pe)
def s4_29 := job4.block.steps[29]'(by decide +kernel)
theorem s4_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_29 :=
  S8FlexTree.price_substep r job4 _ s4_29 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K28End31MixedD2.paid pe)
def s4_30 := job4.block.steps[30]'(by decide +kernel)
theorem s4_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_30 :=
  S8FlexTree.price_substep r job4 _ s4_30 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K28End31MixedD2.paid pe)
def s4_31 := job4.block.steps[31]'(by decide +kernel)
theorem s4_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_31 :=
  S8FlexTree.price_substep r job4 _ s4_31 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K28End31MixedD2.paid pe)
def s4_32 := job4.block.steps[32]'(by decide +kernel)
theorem s4_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_32 :=
  S8FlexTree.price_substep r job4 _ s4_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K32End35D2.paid pe)
def s4_33 := job4.block.steps[33]'(by decide +kernel)
theorem s4_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_33 :=
  S8FlexTree.price_substep r job4 _ s4_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K32End35D2.paid pe)
def s4_34 := job4.block.steps[34]'(by decide +kernel)
theorem s4_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_34 :=
  S8FlexTree.price_substep r job4 _ s4_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K32End35D2.paid pe)
def s4_35 := job4.block.steps[35]'(by decide +kernel)
theorem s4_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_35 :=
  S8FlexTree.price_substep r job4 _ s4_35 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K32End35D2.paid pe)
def s4_36 := job4.block.steps[36]'(by decide +kernel)
theorem s4_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_36 :=
  S8FlexTree.price_substep r job4 _ s4_36 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K36End39D2.paid pe)
def s4_37 := job4.block.steps[37]'(by decide +kernel)
theorem s4_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_37 :=
  S8FlexTree.price_substep r job4 _ s4_37 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K36End39D2.paid pe)
def s4_38 := job4.block.steps[38]'(by decide +kernel)
theorem s4_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_38 :=
  S8FlexTree.price_substep r job4 _ s4_38 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K36End39D2.paid pe)
def s4_39 := job4.block.steps[39]'(by decide +kernel)
theorem s4_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_39 :=
  S8FlexTree.price_substep r job4 _ s4_39 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K36End39D2.paid pe)
def s4_40 := job4.block.steps[40]'(by decide +kernel)
theorem s4_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_40 :=
  S8FlexTree.price_substep r job4 _ s4_40 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K40End43D2.paid pe)
def s4_41 := job4.block.steps[41]'(by decide +kernel)
theorem s4_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_41 :=
  S8FlexTree.price_substep r job4 _ s4_41 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K40End43D2.paid pe)
def s4_42 := job4.block.steps[42]'(by decide +kernel)
theorem s4_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_42 :=
  S8FlexTree.price_substep r job4 _ s4_42 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K40End43D2.paid pe)
def s4_43 := job4.block.steps[43]'(by decide +kernel)
theorem s4_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_43 :=
  S8FlexTree.price_substep r job4 _ s4_43 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K40End43D2.paid pe)
def s4_44 := job4.block.steps[44]'(by decide +kernel)
theorem s4_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_44 :=
  S8FlexTree.price_substep r job4 _ s4_44 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K44End47D2.paid pe)
def s4_45 := job4.block.steps[45]'(by decide +kernel)
theorem s4_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_45 :=
  S8FlexTree.price_substep r job4 _ s4_45 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K44End47D2.paid pe)
def s4_46 := job4.block.steps[46]'(by decide +kernel)
theorem s4_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_46 :=
  S8FlexTree.price_substep r job4 _ s4_46 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K44End47D2.paid pe)
def s4_47 := job4.block.steps[47]'(by decide +kernel)
theorem s4_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_47 :=
  S8FlexTree.price_substep r job4 _ s4_47 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K44End47D2.paid pe)
def s4_48 := job4.block.steps[48]'(by decide +kernel)
theorem s4_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_48 :=
  S8FlexTree.price_substep r job4 _ s4_48 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K48End51MixedD2.paid pe)
def s4_49 := job4.block.steps[49]'(by decide +kernel)
theorem s4_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_49 :=
  S8FlexTree.price_substep r job4 _ s4_49 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K48End51MixedD2.paid pe)
def s4_50 := job4.block.steps[50]'(by decide +kernel)
theorem s4_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_50 :=
  S8FlexTree.price_substep r job4 _ s4_50 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K48End51MixedD2.paid pe)
def s4_51 := job4.block.steps[51]'(by decide +kernel)
theorem s4_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_51 :=
  S8FlexTree.price_substep r job4 _ s4_51 context.adm context.deg (by decide +kernel) (ActualCoupon240J4K48End51MixedD2.paid pe)
def s4_52 := job4.block.steps[52]'(by decide +kernel)
theorem s4_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_52 :=
  S8FlexTree.price_substep r job4 _ s4_52 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K52End55D2.paid pe)
def s4_53 := job4.block.steps[53]'(by decide +kernel)
theorem s4_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_53 :=
  S8FlexTree.price_substep r job4 _ s4_53 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K52End55D2.paid pe)
def s4_54 := job4.block.steps[54]'(by decide +kernel)
theorem s4_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_54 :=
  S8FlexTree.price_substep r job4 _ s4_54 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K52End55D2.paid pe)
def s4_55 := job4.block.steps[55]'(by decide +kernel)
theorem s4_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_55 :=
  S8FlexTree.price_substep r job4 _ s4_55 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K52End55D2.paid pe)
def s4_56 := job4.block.steps[56]'(by decide +kernel)
theorem s4_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_56 :=
  S8FlexTree.price_substep r job4 _ s4_56 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K56End59D2.paid pe)
def s4_57 := job4.block.steps[57]'(by decide +kernel)
theorem s4_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_57 :=
  S8FlexTree.price_substep r job4 _ s4_57 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K56End59D2.paid pe)
def s4_58 := job4.block.steps[58]'(by decide +kernel)
theorem s4_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_58 :=
  S8FlexTree.price_substep r job4 _ s4_58 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K56End59D2.paid pe)
def s4_59 := job4.block.steps[59]'(by decide +kernel)
theorem s4_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_59 :=
  S8FlexTree.price_substep r job4 _ s4_59 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K56End59D2.paid pe)
def s4_60 := job4.block.steps[60]'(by decide +kernel)
theorem s4_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_60 :=
  S8FlexTree.price_substep r job4 _ s4_60 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K60End61D2.paid pe)
def s4_61 := job4.block.steps[61]'(by decide +kernel)
theorem s4_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_61 :=
  S8FlexTree.price_substep r job4 _ s4_61 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ4K60End61D2.paid pe)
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
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K0End3D2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K0End3D2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K0End3D2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K0End3D2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K4End7D2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K4End7D2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K4End7D2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K4End7D2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K8End11D2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K8End11D2.paid pe)
def s5_10 := job5.block.steps[10]'(by decide +kernel)
theorem s5_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_10 :=
  S8FlexTree.price_substep r job5 _ s5_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K8End11D2.paid pe)
def s5_11 := job5.block.steps[11]'(by decide +kernel)
theorem s5_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_11 :=
  S8FlexTree.price_substep r job5 _ s5_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K8End11D2.paid pe)
def s5_12 := job5.block.steps[12]'(by decide +kernel)
theorem s5_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_12 :=
  S8FlexTree.price_substep r job5 _ s5_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K12End15D2.paid pe)
def s5_13 := job5.block.steps[13]'(by decide +kernel)
theorem s5_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_13 :=
  S8FlexTree.price_substep r job5 _ s5_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K12End15D2.paid pe)
def s5_14 := job5.block.steps[14]'(by decide +kernel)
theorem s5_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_14 :=
  S8FlexTree.price_substep r job5 _ s5_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K12End15D2.paid pe)
def s5_15 := job5.block.steps[15]'(by decide +kernel)
theorem s5_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_15 :=
  S8FlexTree.price_substep r job5 _ s5_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K12End15D2.paid pe)
def s5_16 := job5.block.steps[16]'(by decide +kernel)
theorem s5_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_16 :=
  S8FlexTree.price_substep r job5 _ s5_16 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K16End19D2.paid pe)
def s5_17 := job5.block.steps[17]'(by decide +kernel)
theorem s5_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_17 :=
  S8FlexTree.price_substep r job5 _ s5_17 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K16End19D2.paid pe)
def s5_18 := job5.block.steps[18]'(by decide +kernel)
theorem s5_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_18 :=
  S8FlexTree.price_substep r job5 _ s5_18 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K16End19D2.paid pe)
def s5_19 := job5.block.steps[19]'(by decide +kernel)
theorem s5_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_19 :=
  S8FlexTree.price_substep r job5 _ s5_19 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K16End19D2.paid pe)
def s5_20 := job5.block.steps[20]'(by decide +kernel)
theorem s5_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_20 :=
  S8FlexTree.price_substep r job5 _ s5_20 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K20End23MixedD2.paid pe)
def s5_21 := job5.block.steps[21]'(by decide +kernel)
theorem s5_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_21 :=
  S8FlexTree.price_substep r job5 _ s5_21 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K20End23MixedD2.paid pe)
def s5_22 := job5.block.steps[22]'(by decide +kernel)
theorem s5_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_22 :=
  S8FlexTree.price_substep r job5 _ s5_22 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K20End23MixedD2.paid pe)
def s5_23 := job5.block.steps[23]'(by decide +kernel)
theorem s5_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_23 :=
  S8FlexTree.price_substep r job5 _ s5_23 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K20End23MixedD2.paid pe)
def s5_24 := job5.block.steps[24]'(by decide +kernel)
theorem s5_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_24 :=
  S8FlexTree.price_substep r job5 _ s5_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K24End27D2.paid pe)
def s5_25 := job5.block.steps[25]'(by decide +kernel)
theorem s5_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_25 :=
  S8FlexTree.price_substep r job5 _ s5_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K24End27D2.paid pe)
def s5_26 := job5.block.steps[26]'(by decide +kernel)
theorem s5_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_26 :=
  S8FlexTree.price_substep r job5 _ s5_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K24End27D2.paid pe)
def s5_27 := job5.block.steps[27]'(by decide +kernel)
theorem s5_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_27 :=
  S8FlexTree.price_substep r job5 _ s5_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K24End27D2.paid pe)
def s5_28 := job5.block.steps[28]'(by decide +kernel)
theorem s5_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_28 :=
  S8FlexTree.price_substep r job5 _ s5_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K28End31D2.paid pe)
def s5_29 := job5.block.steps[29]'(by decide +kernel)
theorem s5_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_29 :=
  S8FlexTree.price_substep r job5 _ s5_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K28End31D2.paid pe)
def s5_30 := job5.block.steps[30]'(by decide +kernel)
theorem s5_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_30 :=
  S8FlexTree.price_substep r job5 _ s5_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K28End31D2.paid pe)
def s5_31 := job5.block.steps[31]'(by decide +kernel)
theorem s5_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_31 :=
  S8FlexTree.price_substep r job5 _ s5_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K28End31D2.paid pe)
def s5_32 := job5.block.steps[32]'(by decide +kernel)
theorem s5_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_32 :=
  S8FlexTree.price_substep r job5 _ s5_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K32End35D2.paid pe)
def s5_33 := job5.block.steps[33]'(by decide +kernel)
theorem s5_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_33 :=
  S8FlexTree.price_substep r job5 _ s5_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K32End35D2.paid pe)
def s5_34 := job5.block.steps[34]'(by decide +kernel)
theorem s5_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_34 :=
  S8FlexTree.price_substep r job5 _ s5_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K32End35D2.paid pe)
def s5_35 := job5.block.steps[35]'(by decide +kernel)
theorem s5_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_35 :=
  S8FlexTree.price_substep r job5 _ s5_35 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K32End35D2.paid pe)
def s5_36 := job5.block.steps[36]'(by decide +kernel)
theorem s5_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_36 :=
  S8FlexTree.price_substep r job5 _ s5_36 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K36End39D2.paid pe)
def s5_37 := job5.block.steps[37]'(by decide +kernel)
theorem s5_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_37 :=
  S8FlexTree.price_substep r job5 _ s5_37 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K36End39D2.paid pe)
def s5_38 := job5.block.steps[38]'(by decide +kernel)
theorem s5_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_38 :=
  S8FlexTree.price_substep r job5 _ s5_38 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K36End39D2.paid pe)
def s5_39 := job5.block.steps[39]'(by decide +kernel)
theorem s5_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_39 :=
  S8FlexTree.price_substep r job5 _ s5_39 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ5K36End39D2.paid pe)
def s5_40 := job5.block.steps[40]'(by decide +kernel)
theorem s5_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_40 :=
  S8FlexTree.price_substep r job5 _ s5_40 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K40End43MixedD2.paid pe)
def s5_41 := job5.block.steps[41]'(by decide +kernel)
theorem s5_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_41 :=
  S8FlexTree.price_substep r job5 _ s5_41 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K40End43MixedD2.paid pe)
def s5_42 := job5.block.steps[42]'(by decide +kernel)
theorem s5_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_42 :=
  S8FlexTree.price_substep r job5 _ s5_42 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K40End43MixedD2.paid pe)
def s5_43 := job5.block.steps[43]'(by decide +kernel)
theorem s5_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_43 :=
  S8FlexTree.price_substep r job5 _ s5_43 context.adm context.deg (by decide +kernel) (ActualCoupon240J5K40End43MixedD2.paid pe)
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
end
end ClosedCusp.Dyadic240.Exec
