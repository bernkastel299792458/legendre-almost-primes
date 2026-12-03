import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic237Prices001
import S8.RealRows.Dyadic237Prices002
import S8.RealRows.Dyadic237Prices003
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K8End11D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K8End11D2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K8End11D2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K8End11D2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K12End15D2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K12End15D2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K12End15D2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K12End15D2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K16End19D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K16End19D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K16End19D2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K16End19D2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K20End23D2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K20End23D2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K20End23D2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K20End23D2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K24End27D2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K24End27D2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K24End27D2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K24End27D2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K28End31D2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K28End31D2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K28End31D2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K28End31D2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K32End34D2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K32End34D2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ8K32End34D2.paid pe)
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job8.block.steps, PrimeHeightJob r job8 s := by
  intro s hs
  change s∈[s8_0,s8_1,s8_2,s8_3,s8_4,s8_5,s8_6,s8_7,s8_8,s8_9,s8_10,s8_11,s8_12,s8_13,s8_14,s8_15,s8_16,s8_17,s8_18,s8_19,s8_20,s8_21,s8_22,s8_23,s8_24,s8_25,s8_26,s8_27,s8_28,s8_29,s8_30,s8_31,s8_32,s8_33,s8_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s8_0_paid pe
  · exact s8_1_paid pe
  · exact s8_2_paid pe
  · exact s8_3_paid pe
  · exact s8_4_paid pe
  · exact s8_5_paid pe
  · exact s8_6_paid pe
  · exact s8_7_paid pe
  · exact s8_8_paid pe
  · exact s8_9_paid pe
  · exact s8_10_paid pe
  · exact s8_11_paid pe
  · exact s8_12_paid pe
  · exact s8_13_paid pe
  · exact s8_14_paid pe
  · exact s8_15_paid pe
  · exact s8_16_paid pe
  · exact s8_17_paid pe
  · exact s8_18_paid pe
  · exact s8_19_paid pe
  · exact s8_20_paid pe
  · exact s8_21_paid pe
  · exact s8_22_paid pe
  · exact s8_23_paid pe
  · exact s8_24_paid pe
  · exact s8_25_paid pe
  · exact s8_26_paid pe
  · exact s8_27_paid pe
  · exact s8_28_paid pe
  · exact s8_29_paid pe
  · exact s8_30_paid pe
  · exact s8_31_paid pe
  · exact s8_32_paid pe
  · exact s8_33_paid pe
  · exact s8_34_paid pe
#print axioms paid8
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K0End3D2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K8End11D2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K8End11D2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K8End11D2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K8End11D2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K12End15D2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K12End15D2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K12End15D2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K12End15D2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K16End19D2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K16End19D2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K16End19D2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K16End19D2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K20End23D2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K20End23D2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K20End23D2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K20End23D2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K24End27D2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K24End27D2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K24End27D2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K24End27D2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K28End31D2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K28End31D2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K28End31D2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K28End31D2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K32End35D2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K32End35D2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K32End35D2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K32End35D2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K36End39D2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K36End39D2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K36End39D2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K36End39D2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K40End43D2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K40End43D2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K40End43D2.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ9K40End43D2.paid pe)
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job9.block.steps, PrimeHeightJob r job9 s := by
  intro s hs
  change s∈[s9_0,s9_1,s9_2,s9_3,s9_4,s9_5,s9_6,s9_7,s9_8,s9_9,s9_10,s9_11,s9_12,s9_13,s9_14,s9_15,s9_16,s9_17,s9_18,s9_19,s9_20,s9_21,s9_22,s9_23,s9_24,s9_25,s9_26,s9_27,s9_28,s9_29,s9_30,s9_31,s9_32,s9_33,s9_34,s9_35,s9_36,s9_37,s9_38,s9_39,s9_40,s9_41,s9_42,s9_43] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s9_0_paid pe
  · exact s9_1_paid pe
  · exact s9_2_paid pe
  · exact s9_3_paid pe
  · exact s9_4_paid pe
  · exact s9_5_paid pe
  · exact s9_6_paid pe
  · exact s9_7_paid pe
  · exact s9_8_paid pe
  · exact s9_9_paid pe
  · exact s9_10_paid pe
  · exact s9_11_paid pe
  · exact s9_12_paid pe
  · exact s9_13_paid pe
  · exact s9_14_paid pe
  · exact s9_15_paid pe
  · exact s9_16_paid pe
  · exact s9_17_paid pe
  · exact s9_18_paid pe
  · exact s9_19_paid pe
  · exact s9_20_paid pe
  · exact s9_21_paid pe
  · exact s9_22_paid pe
  · exact s9_23_paid pe
  · exact s9_24_paid pe
  · exact s9_25_paid pe
  · exact s9_26_paid pe
  · exact s9_27_paid pe
  · exact s9_28_paid pe
  · exact s9_29_paid pe
  · exact s9_30_paid pe
  · exact s9_31_paid pe
  · exact s9_32_paid pe
  · exact s9_33_paid pe
  · exact s9_34_paid pe
  · exact s9_35_paid pe
  · exact s9_36_paid pe
  · exact s9_37_paid pe
  · exact s9_38_paid pe
  · exact s9_39_paid pe
  · exact s9_40_paid pe
  · exact s9_41_paid pe
  · exact s9_42_paid pe
  · exact s9_43_paid pe
#print axioms paid9
def s10_0 := job10.block.steps[0]'(by decide +kernel)
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.026884261, Lean charge ≤ 0.026884261. -/
def b010_2 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (82217276618709481/250000000000000000) (1090209833847800947/1000000000000000000) (500240318204760893/500000000000000000),
   ⟨(56576615389/200000000000), (299222270727/1000000000000), (250000000000000181/250000000000000000), (21/50), (47429/250000), (331762820381685789/250000000000000000), (412393206104737/1000000000000000000), 4, 14258225996, (163357076839167237/1000000000000000000), 20, [((142881/500000), (5062819972141347/500000000000000000)), ((291521/1000000), (3007838776254903/100000000000000000)), ((297279/1000000), (49637435188199881/1000000000000000000))]⟩,
   (136136190833333333333333567513/481245440000000000000000832000), 700, (26884261007726739/1000000000000000000)⟩

theorem b010_2_check : b010_2.check r 240 = true := by decide +kernel

def b010_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (408381411055018199193/2500000000000000000000), (21/50), (1000000000000000723442646826439/1000000000000000000000000000000), (66599314967930542608224588967/50000000000000000000000000000), (228344023152463925137011/200000000000000000000000000000)⟩
theorem b010_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82217276618709481/250000000000000000):ℚ):ℝ)*ℓ + (((1090209833847800947/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((136136190833333333333333567513/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3081/25) b010_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3081/25) b010_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82217276618709481/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3081/25) b010_2_w := by decide +kernel
  have ed : ((1090209833847800947/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3081/25) b010_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_2 (40073448833333333333333402789/120311360000000000000000208000) (500240318204760893/500000000000000000) ⟨(82217276618709481/250000000000000000),(1090209833847800947/1000000000000000000),(2527218146733493/1000000000000000000),(1481021762695213683/500000000000000000),(182075856319033/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(107673710406825923/1000000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K8End11D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K8End11D2.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K8End11D2.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K8End11D2.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  S8FlexTree.price_substep r job10 _ s10_12 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K12End15D2.paid pe)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  S8FlexTree.price_substep r job10 _ s10_13 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K12End15D2.paid pe)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  S8FlexTree.price_substep r job10 _ s10_14 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K12End15D2.paid pe)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  S8FlexTree.price_substep r job10 _ s10_15 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K12End15D2.paid pe)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  S8FlexTree.price_substep r job10 _ s10_16 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K16End19D2.paid pe)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  S8FlexTree.price_substep r job10 _ s10_17 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K16End19D2.paid pe)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  S8FlexTree.price_substep r job10 _ s10_18 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K16End19D2.paid pe)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  S8FlexTree.price_substep r job10 _ s10_19 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K16End19D2.paid pe)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  S8FlexTree.price_substep r job10 _ s10_20 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K20End23D2.paid pe)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  S8FlexTree.price_substep r job10 _ s10_21 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K20End23D2.paid pe)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  S8FlexTree.price_substep r job10 _ s10_22 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K20End23D2.paid pe)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  S8FlexTree.price_substep r job10 _ s10_23 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K20End23D2.paid pe)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  S8FlexTree.price_substep r job10 _ s10_24 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K24End27D2.paid pe)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  S8FlexTree.price_substep r job10 _ s10_25 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K24End27D2.paid pe)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  S8FlexTree.price_substep r job10 _ s10_26 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K24End27D2.paid pe)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  S8FlexTree.price_substep r job10 _ s10_27 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K24End27D2.paid pe)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  S8FlexTree.price_substep r job10 _ s10_28 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K28End31D2.paid pe)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  S8FlexTree.price_substep r job10 _ s10_29 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K28End31D2.paid pe)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  S8FlexTree.price_substep r job10 _ s10_30 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K28End31D2.paid pe)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  S8FlexTree.price_substep r job10 _ s10_31 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K28End31D2.paid pe)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  S8FlexTree.price_substep r job10 _ s10_32 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K32End35D2.paid pe)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  S8FlexTree.price_substep r job10 _ s10_33 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K32End35D2.paid pe)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  S8FlexTree.price_substep r job10 _ s10_34 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K32End35D2.paid pe)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  S8FlexTree.price_substep r job10 _ s10_35 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K32End35D2.paid pe)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  S8FlexTree.price_substep r job10 _ s10_36 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K36End39D2.paid pe)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  S8FlexTree.price_substep r job10 _ s10_37 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K36End39D2.paid pe)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  S8FlexTree.price_substep r job10 _ s10_38 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K36End39D2.paid pe)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  S8FlexTree.price_substep r job10 _ s10_39 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K36End39D2.paid pe)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  S8FlexTree.price_substep r job10 _ s10_40 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K40End43D2.paid pe)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  S8FlexTree.price_substep r job10 _ s10_41 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K40End43D2.paid pe)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  S8FlexTree.price_substep r job10 _ s10_42 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K40End43D2.paid pe)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  S8FlexTree.price_substep r job10 _ s10_43 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K40End43D2.paid pe)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  S8FlexTree.price_substep r job10 _ s10_44 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K44End47D2.paid pe)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  S8FlexTree.price_substep r job10 _ s10_45 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K44End47D2.paid pe)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  S8FlexTree.price_substep r job10 _ s10_46 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K44End47D2.paid pe)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  S8FlexTree.price_substep r job10 _ s10_47 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K44End47D2.paid pe)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  S8FlexTree.price_substep r job10 _ s10_48 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K48End51D2.paid pe)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  S8FlexTree.price_substep r job10 _ s10_49 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K48End51D2.paid pe)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  S8FlexTree.price_substep r job10 _ s10_50 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K48End51D2.paid pe)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  S8FlexTree.price_substep r job10 _ s10_51 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K48End51D2.paid pe)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  S8FlexTree.price_substep r job10 _ s10_52 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ10K52End53D2.paid pe)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  LocalHeight.absolute pe context job10 s10_53 b010_2 (40073448833333333333333402789/120311360000000000000000208000) (500240318204760893/500000000000000000) ⟨(82217276618709481/250000000000000000),(1090209833847800947/1000000000000000000),(142326603265467331/1000000000000000000),(1481021762695213683/500000000000000000),(256351417467009/25000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b010_2_check rfl (b010_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K0End3D2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  S8FlexTree.price_substep r job11 _ s11_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K8End11D2.paid pe)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  S8FlexTree.price_substep r job11 _ s11_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K8End11D2.paid pe)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  S8FlexTree.price_substep r job11 _ s11_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K8End11D2.paid pe)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  S8FlexTree.price_substep r job11 _ s11_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ11K8End11D2.paid pe)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0156209829, Lean charge ≤ 0.0156209829. -/
def b011_3 : PairBlock :=
  ⟨.square (2063/6240) (329379851409574701/1000000000000000000) (1202504573128716683/1000000000000000000) (500240318204760893/500000000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (500000000000000031/500000000000000000), (21/50), (177227/1000000), (82733361540358557/62500000000000000), (172212819880481/250000000000000000), 4, 3059310742, (20419637741984899/125000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (7810491454258397/500000000000000000)⟩

theorem b011_3_check : b011_3.check r 240 = true := by decide +kernel

def b011_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (1000000000000000061257217173843/1000000000000000000000000000000), (83249052177642750811608167709/62500000000000000000000000000), (315940785749729463944097/250000000000000000000000000000)⟩
theorem b011_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379851409574701/1000000000000000000):ℚ):ℝ)*ℓ + (((1202504573128716683/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (3081/25) b011_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (3081/25) b011_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379851409574701/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (3081/25) b011_3_w := by decide +kernel
  have ed : ((1202504573128716683/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (3081/25) b011_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_3 (2063/6240) (500240318204760893/500000000000000000) ⟨(329379851409574701/1000000000000000000),(1202504573128716683/1000000000000000000),(109741153149873621/1000000000000000000),(2949719337379808163/1000000000000000000),(7840245816717183/1000000000000000000)⟩ ⟨(2063/6240),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_3 (2063/6240) (500240318204760893/500000000000000000) ⟨(329379851409574701/1000000000000000000),(1202504573128716683/1000000000000000000),(28899667170880251/250000000000000000),(2949719337379808163/1000000000000000000),(2064681189667941/250000000000000000)⟩ ⟨(2063/6240),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_3 (2063/6240) (500240318204760893/500000000000000000) ⟨(329379851409574701/1000000000000000000),(1202504573128716683/1000000000000000000),(128268335358870611/1000000000000000000),(2949719337379808163/1000000000000000000),(4581942374622387/500000000000000000)⟩ ⟨(2063/6240),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_3 (2063/6240) (500240318204760893/500000000000000000) ⟨(329379851409574701/1000000000000000000),(1202504573128716683/1000000000000000000),(142326603265467331/1000000000000000000),(2949719337379808163/1000000000000000000),(1016825068655597/100000000000000000)⟩ ⟨(2063/6240),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_3_check rfl (b011_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0147124766, Lean charge ≤ 0.0147124766. -/
def b011_4 : PairBlock :=
  ⟨.square (20591/62400) (328917844772103423/1000000000000000000) (242279912867230481/200000000000000000) (500240318204760893/500000000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (1000000000000000053/1000000000000000000), (21/50), (175977/1000000), (20676534800849379/15625000000000000), (45321733050207/62500000000000000), 4, 2622530373, (2041963840719521/12500000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (14712476640586397/1000000000000000000)⟩

theorem b011_4_check : b011_4.check r 240 = true := by decide +kernel

def b011_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (1000000000000000052511472728881/1000000000000000000000000000000), (33299611010883159300405466389/25000000000000000000000000000), (129663038946899864844537/100000000000000000000000000000)⟩
theorem b011_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328917844772103423/1000000000000000000):ℚ):ℝ)*ℓ + (((242279912867230481/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (3081/25) b011_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (3081/25) b011_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328917844772103423/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (3081/25) b011_4_w := by decide +kernel
  have ed : ((242279912867230481/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (3081/25) b011_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_4 (20591/62400) (500240318204760893/500000000000000000) ⟨(328917844772103423/1000000000000000000),(242279912867230481/200000000000000000),(109741153149873621/1000000000000000000),(7382807410761751/2500000000000000),(7858301305523563/1000000000000000000)⟩ ⟨(20591/62400),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_4 (20591/62400) (500240318204760893/500000000000000000) ⟨(328917844772103423/1000000000000000000),(242279912867230481/200000000000000000),(28899667170880251/250000000000000000),(7382807410761751/2500000000000000),(8277743972599627/1000000000000000000)⟩ ⟨(20591/62400),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_4 (20591/62400) (500240318204760893/500000000000000000) ⟨(328917844772103423/1000000000000000000),(242279912867230481/200000000000000000),(128268335358870611/1000000000000000000),(7382807410761751/2500000000000000),(2296247119417817/250000000000000000)⟩ ⟨(20591/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_4 (20591/62400) (500240318204760893/500000000000000000) ⟨(328917844772103423/1000000000000000000),(242279912867230481/200000000000000000),(142326603265467331/1000000000000000000),(7382807410761751/2500000000000000),(10191667393218423/1000000000000000000)⟩ ⟨(20591/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_4_check rfl (b011_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.013832761, Lean charge ≤ 0.013832761. -/
def b011_5 : PairBlock :=
  ⟨.square (2569/7800) (328443943884006031/1000000000000000000) (305068714167307053/250000000000000000) (500240318204760893/500000000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (500000000000000023/500000000000000000), (21/50), (174727/1000000), (66141985989527193/50000000000000000), (152671336824269/200000000000000000), 4, 2248109505, (81678556732783133/500000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (864547562735801/62500000000000000)⟩

theorem b011_5_check : b011_5.check r 240 = true := by decide +kernel

def b011_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (1000000000000000045014365578029/1000000000000000000000000000000), (166498004471356588732124396427/125000000000000000000000000000), (665176214470422625201191/500000000000000000000000000000)⟩
theorem b011_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328443943884006031/1000000000000000000):ℚ):ℝ)*ℓ + (((305068714167307053/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (3081/25) b011_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (3081/25) b011_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328443943884006031/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (3081/25) b011_5_w := by decide +kernel
  have ed : ((305068714167307053/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (3081/25) b011_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_5 (2569/7800) (500240318204760893/500000000000000000) ⟨(328443943884006031/1000000000000000000),(305068714167307053/250000000000000000),(109741153149873621/1000000000000000000),(184789987958408577/62500000000000000),(393849023323457/50000000000000000)⟩ ⟨(2569/7800),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_5 (2569/7800) (500240318204760893/500000000000000000) ⟨(328443943884006031/1000000000000000000),(305068714167307053/250000000000000000),(28899667170880251/250000000000000000),(184789987958408577/62500000000000000),(8297420147630201/1000000000000000000)⟩ ⟨(2569/7800),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_5 (2569/7800) (500240318204760893/500000000000000000) ⟨(328443943884006031/1000000000000000000),(305068714167307053/250000000000000000),(128268335358870611/1000000000000000000),(184789987958408577/62500000000000000),(9206821170436191/1000000000000000000)⟩ ⟨(2569/7800),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_5 (2569/7800) (500240318204760893/500000000000000000) ⟨(328443943884006031/1000000000000000000),(305068714167307053/250000000000000000),(142326603265467331/1000000000000000000),(184789987958408577/62500000000000000),(5107946479521207/500000000000000000)⟩ ⟨(2569/7800),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0129875465, Lean charge ≤ 0.0129875465. -/
def b011_6 : PairBlock :=
  ⟨.square (20513/62400) (327958223528402357/1000000000000000000) (1229130674263835271/1000000000000000000) (500240318204760893/500000000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (1000000000000000039/1000000000000000000), (21/50), (173477/1000000), (330589263246451719/250000000000000000), (803578917849427/1000000000000000000), 4, 1927145019, (32671424141501847/200000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (6493773236622437/500000000000000000)⟩

theorem b011_6_check : b011_6.check r 240 = true := by decide +kernel

def b011_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (500000000000000019293813362027/500000000000000000000000000000), (166497952572761409366088886277/125000000000000000000000000000), (682475746196877970371241/500000000000000000000000000000)⟩
theorem b011_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327958223528402357/1000000000000000000):ℚ):ℝ)*ℓ + (((1229130674263835271/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (3081/25) b011_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (3081/25) b011_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327958223528402357/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (3081/25) b011_6_w := by decide +kernel
  have ed : ((1229130674263835271/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (3081/25) b011_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_6 (20513/62400) (500240318204760893/500000000000000000) ⟨(327958223528402357/1000000000000000000),(1229130674263835271/1000000000000000000),(109741153149873621/1000000000000000000),(2960269976787899877/1000000000000000000),(7896286021787107/1000000000000000000)⟩ ⟨(20513/62400),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_6 (20513/62400) (500240318204760893/500000000000000000) ⟨(327958223528402357/1000000000000000000),(1229130674263835271/1000000000000000000),(28899667170880251/250000000000000000),(2960269976787899877/1000000000000000000),(8317756151297897/1000000000000000000)⟩ ⟨(20513/62400),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_6 (20513/62400) (500240318204760893/500000000000000000) ⟨(327958223528402357/1000000000000000000),(1229130674263835271/1000000000000000000),(128268335358870611/1000000000000000000),(2960269976787899877/1000000000000000000),(1153673251169629/125000000000000000)⟩ ⟨(20513/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_6 (20513/62400) (500240318204760893/500000000000000000) ⟨(327958223528402357/1000000000000000000),(1229130674263835271/1000000000000000000),(142326603265467331/1000000000000000000),(2960269976787899877/1000000000000000000),(409637236582963/40000000000000000)⟩ ⟨(20513/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0121662085, Lean charge ≤ 0.0121662085. -/
def b011_7 : PairBlock :=
  ⟨.square (10237/31200) (327460757582272261/1000000000000000000) (247593447774211397/200000000000000000) (500240318204760893/500000000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (500000000000000017/500000000000000000), (21/50), (172227/1000000), (330462238463443881/250000000000000000), (845920512185373/1000000000000000000), 4, 1652004903, (163357129155592229/1000000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (12166208481355607/1000000000000000000)⟩

theorem b011_7_check : b011_7.check r 240 = true := by decide +kernel

def b011_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (1000000000000000033078438784477/1000000000000000000000000000000), (332995798648833066208035135303/250000000000000000000000000000), (1400450388977930654954899/1000000000000000000000000000000)⟩
theorem b011_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327460757582272261/1000000000000000000):ℚ):ℝ)*ℓ + (((247593447774211397/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (3081/25) b011_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (3081/25) b011_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327460757582272261/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (3081/25) b011_7_w := by decide +kernel
  have ed : ((247593447774211397/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (3081/25) b011_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_7 (10237/31200) (500240318204760893/500000000000000000) ⟨(327460757582272261/1000000000000000000),(247593447774211397/200000000000000000),(109741153149873621/1000000000000000000),(2964013612537682759/1000000000000000000),(79162209235817/10000000000000000)⟩ ⟨(10237/31200),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_7 (10237/31200) (500240318204760893/500000000000000000) ⟨(327460757582272261/1000000000000000000),(247593447774211397/200000000000000000),(28899667170880251/250000000000000000),(2964013612537682759/1000000000000000000),(2084688773319427/250000000000000000)⟩ ⟨(10237/31200),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_7 (10237/31200) (500240318204760893/500000000000000000) ⟨(327460757582272261/1000000000000000000),(247593447774211397/200000000000000000),(128268335358870611/1000000000000000000),(2964013612537682759/1000000000000000000),(370107457797223/40000000000000000)⟩ ⟨(10237/31200),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_7 (10237/31200) (500240318204760893/500000000000000000) ⟨(327460757582272261/1000000000000000000),(247593447774211397/200000000000000000),(142326603265467331/1000000000000000000),(2964013612537682759/1000000000000000000),(1026678508848621/100000000000000000)⟩ ⟨(10237/31200),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0113815513, Lean charge ≤ 0.0113815513. -/
def b011_8 : PairBlock :=
  ⟨.square (4087/12480) (326951619030640793/1000000000000000000) (311696192474603451/250000000000000000) (500240318204760893/500000000000000000),
   ⟨(154583333333/500000000000), (310416666667/1000000000000), (1000000000000000029/1000000000000000000), (21/50), (170977/1000000), (165164260291600791/125000000000000000), (445246569466403/500000000000000000), 4, 1416146772, (81678569505348509/500000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (5690775645973087/500000000000000000)⟩

theorem b011_8_check : b011_8.check r 240 = true := by decide +kernel

def b011_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (287793074047575944423/5000000000000000000000), (21/50), (200000000000000005671160448623/200000000000000000000000000000), (332995689382436846348710200201/250000000000000000000000000000), (1436872521051217096599933/1000000000000000000000000000000)⟩
theorem b011_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((326951619030640793/1000000000000000000):ℚ):ℝ)*ℓ + (((311696192474603451/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4087/12480):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (4087/12480) (371/1200) (3081/25) b011_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (4087/12480) (371/1200) (3081/25) b011_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((326951619030640793/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (4087/12480) (371/1200) (3081/25) b011_8_w := by decide +kernel
  have ed : ((311696192474603451/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (4087/12480) (371/1200) (3081/25) b011_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_8 (4087/12480) (500240318204760893/500000000000000000) ⟨(326951619030640793/1000000000000000000),(311696192474603451/250000000000000000),(109741153149873621/1000000000000000000),(593574176781978787/200000000000000000),(3968394177262021/500000000000000000)⟩ ⟨(4087/12480),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_8 (4087/12480) (500240318204760893/500000000000000000) ⟨(326951619030640793/1000000000000000000),(311696192474603451/250000000000000000),(28899667170880251/250000000000000000),(593574176781978787/200000000000000000),(8360420326118189/1000000000000000000)⟩ ⟨(4087/12480),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_8 (4087/12480) (500240318204760893/500000000000000000) ⟨(326951619030640793/1000000000000000000),(311696192474603451/250000000000000000),(128268335358870611/1000000000000000000),(593574176781978787/200000000000000000),(4638363098573113/500000000000000000)⟩ ⟨(4087/12480),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_8 (4087/12480) (500240318204760893/500000000000000000) ⟨(326951619030640793/1000000000000000000),(311696192474603451/250000000000000000),(142326603265467331/1000000000000000000),(593574176781978787/200000000000000000),(5146729804240377/500000000000000000)⟩ ⟨(4087/12480),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0106223385, Lean charge ≤ 0.0106223385. -/
def b011_9 : PairBlock :=
  ⟨.square (5099/15600) (163215439990212503/500000000000000000) (125558348445004631/100000000000000000) (500240318204760893/500000000000000000),
   ⟨(155208333333/500000000000), (311666666667/1000000000000), (40000000000000001/40000000000000000), (21/50), (169727/1000000), (33018775693792623/25000000000000000), (93741435402459/100000000000000000), 4, 1213962306, (163357150507161933/1000000000000000000), 20, [((155208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (149/480), 700, (10622338489612713/1000000000000000000)⟩

theorem b011_9_check : b011_9.check r 240 = true := by decide +kernel

def b011_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (516133257740377729467/10000000000000000000000), (21/50), (1000000000000000024307420494947/1000000000000000000000000000000), (166497788637150589613776060209/125000000000000000000000000000), (737120949803462074646597/500000000000000000000000000000)⟩
theorem b011_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163215439990212503/500000000000000000):ℚ):ℝ)*ℓ + (((125558348445004631/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5099/15600):ℚ)*ℓ)) (Real.exp (((149/480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5099/15600) (149/480) (3081/25) b011_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5099/15600) (149/480) (3081/25) b011_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163215439990212503/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5099/15600) (149/480) (3081/25) b011_9_w := by decide +kernel
  have ed : ((125558348445004631/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5099/15600) (149/480) (3081/25) b011_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_9 (5099/15600) (500240318204760893/500000000000000000) ⟨(163215439990212503/500000000000000000),(125558348445004631/100000000000000000),(109741153149873621/1000000000000000000),(2971841989603346237/1000000000000000000),(7957991728746343/1000000000000000000)⟩ ⟨(5099/15600),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_9 (5099/15600) (500240318204760893/500000000000000000) ⟨(163215439990212503/500000000000000000),(125558348445004631/100000000000000000),(28899667170880251/250000000000000000),(2971841989603346237/1000000000000000000),(4191377723091697/500000000000000000)⟩ ⟨(5099/15600),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_9 (5099/15600) (500240318204760893/500000000000000000) ⟨(163215439990212503/500000000000000000),(125558348445004631/100000000000000000),(128268335358870611/1000000000000000000),(2971841989603346237/1000000000000000000),(9301509256531171/1000000000000000000)⟩ ⟨(5099/15600),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_9 (5099/15600) (500240318204760893/500000000000000000) ⟨(163215439990212503/500000000000000000),(125558348445004631/100000000000000000),(142326603265467331/1000000000000000000),(2971841989603346237/1000000000000000000),(10320958902448489/1000000000000000000)⟩ ⟨(5099/15600),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00989096386, Lean charge ≤ 0.00989096386. -/
def b011_10 : PairBlock :=
  ⟨.square (20357/62400) (325898611674085457/1000000000000000000) (1264363597366471193/1000000000000000000) (500240318204760893/500000000000000000),
   ⟨(155833333333/500000000000), (312916666667/1000000000000), (1000000000000000021/1000000000000000000), (21/50), (168477/1000000), (82509894069326193/62500000000000000), (246701976891269/250000000000000000), 4, 1040643886, (163357163918354387/1000000000000000000), 20, [((155833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (187/600), 700, (247274096511827/25000000000000000)⟩

theorem b011_10_check : b011_10.check r 240 = true := by decide +kernel

def b011_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (456805960710923020337/10000000000000000000000), (21/50), (1000000000000000020837029615751/1000000000000000000000000000000), (332995462250519691380252776659/250000000000000000000000000000), (1512583160102873249074447/1000000000000000000000000000000)⟩
theorem b011_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325898611674085457/1000000000000000000):ℚ):ℝ)*ℓ + (((1264363597366471193/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20357/62400):ℚ)*ℓ)) (Real.exp (((187/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20357/62400) (187/600) (3081/25) b011_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20357/62400) (187/600) (3081/25) b011_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325898611674085457/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20357/62400) (187/600) (3081/25) b011_10_w := by decide +kernel
  have ed : ((1264363597366471193/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20357/62400) (187/600) (3081/25) b011_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_10 (20357/62400) (500240318204760893/500000000000000000) ⟨(325898611674085457/1000000000000000000),(1264363597366471193/1000000000000000000),(109741153149873621/1000000000000000000),(743981789407191717/250000000000000000),(3191933877171/400000000000000)⟩ ⟨(20357/62400),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_10 (20357/62400) (500240318204760893/500000000000000000) ⟨(325898611674085457/1000000000000000000),(1264363597366471193/1000000000000000000),(28899667170880251/250000000000000000),(743981789407191717/250000000000000000),(8405764294796413/1000000000000000000)⟩ ⟨(20357/62400),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_10 (20357/62400) (500240318204760893/500000000000000000) ⟨(325898611674085457/1000000000000000000),(1264363597366471193/1000000000000000000),(128268335358870611/1000000000000000000),(743981789407191717/250000000000000000),(9327039885419261/1000000000000000000)⟩ ⟨(20357/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_10 (20357/62400) (500240318204760893/500000000000000000) ⟨(325898611674085457/1000000000000000000),(1264363597366471193/1000000000000000000),(142326603265467331/1000000000000000000),(743981789407191717/250000000000000000),(5174643849938497/500000000000000000)⟩ ⟨(20357/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00919283314, Lean charge ≤ 0.00919283314. -/
def b011_11 : PairBlock :=
  ⟨.square (10159/31200) (20334680281428371/62500000000000000) (159140665157858247/125000000000000000) (500240318204760893/500000000000000000),
   ⟨(156458333333/500000000000), (314166666667/1000000000000), (500000000000000009/500000000000000000), (21/50), (167227/1000000), (41235448473671673/31250000000000000), (129850508776109/125000000000000000), 4, 892070282, (163357179563170923/1000000000000000000), 20, [((156458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (751/2400), 700, (1838566627154331/200000000000000000)⟩

theorem b011_11_check : b011_11.check r 240 = true := by decide +kernel

def b011_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (397602818658734683237/10000000000000000000000), (21/50), (40000000000000000714484374511/40000000000000000000000000000), (166497672117631946815664866593/125000000000000000000000000000), (775960789351061445044469/500000000000000000000000000000)⟩
theorem b011_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((20334680281428371/62500000000000000):ℚ):ℝ)*ℓ + (((159140665157858247/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10159/31200):ℚ)*ℓ)) (Real.exp (((751/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10159/31200) (751/2400) (3081/25) b011_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10159/31200) (751/2400) (3081/25) b011_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((20334680281428371/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10159/31200) (751/2400) (3081/25) b011_11_w := by decide +kernel
  have ed : ((159140665157858247/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10159/31200) (751/2400) (3081/25) b011_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_11 (10159/31200) (500240318204760893/500000000000000000) ⟨(20334680281428371/62500000000000000),(159140665157858247/125000000000000000),(109741153149873621/1000000000000000000),(2980126645269270309/1000000000000000000),(2000580281895391/250000000000000000)⟩ ⟨(10159/31200),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_11 (10159/31200) (500240318204760893/500000000000000000) ⟨(20334680281428371/62500000000000000),(159140665157858247/125000000000000000),(28899667170880251/250000000000000000),(2980126645269270309/1000000000000000000),(8429450959596617/1000000000000000000)⟩ ⟨(10159/31200),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_11 (10159/31200) (500240318204760893/500000000000000000) ⟨(20334680281428371/62500000000000000),(159140665157858247/125000000000000000),(128268335358870611/1000000000000000000),(2980126645269270309/1000000000000000000),(9353322619456999/1000000000000000000)⟩ ⟨(10159/31200),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_11 (10159/31200) (500240318204760893/500000000000000000) ⟨(20334680281428371/62500000000000000),(159140665157858247/125000000000000000),(142326603265467331/1000000000000000000),(2980126645269270309/1000000000000000000),(2075690206704339/200000000000000000)⟩ ⟨(10159/31200),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00851836147, Lean charge ≤ 0.00851836147. -/
def b011_12 : PairBlock :=
  ⟨.square (20279/62400) (324799768019887407/1000000000000000000) (320467216641864093/250000000000000000) (500240318204760893/500000000000000000),
   ⟨(157083333333/500000000000), (315416666667/1000000000000), (62500000000000001/62500000000000000), (21/50), (165977/1000000), (82429845017447313/62500000000000000), (273384994184229/250000000000000000), 4, 764708657, (163357197813619897/1000000000000000000), 20, [((157083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (377/1200), 700, (8518361465287599/1000000000000000000)⟩

theorem b011_12_check : b011_12.check r 240 = true := by decide +kernel

def b011_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (6770448159045117199/200000000000000000000), (21/50), (250000000000000003827980244441/250000000000000000000000000000), (332995223150733191781514012803/250000000000000000000000000000), (1592283088936072828662399/1000000000000000000000000000000)⟩
theorem b011_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324799768019887407/1000000000000000000):ℚ):ℝ)*ℓ + (((320467216641864093/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20279/62400):ℚ)*ℓ)) (Real.exp (((377/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20279/62400) (377/1200) (3081/25) b011_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20279/62400) (377/1200) (3081/25) b011_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324799768019887407/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20279/62400) (377/1200) (3081/25) b011_12_w := by decide +kernel
  have ed : ((320467216641864093/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20279/62400) (377/1200) (3081/25) b011_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_12 (20279/62400) (500240318204760893/500000000000000000) ⟨(324799768019887407/1000000000000000000),(320467216641864093/250000000000000000),(109741153149873621/1000000000000000000),(596888147811774771/200000000000000000),(200636378713313/25000000000000000)⟩ ⟨(20279/62400),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_12 (20279/62400) (500240318204760893/500000000000000000) ⟨(324799768019887407/1000000000000000000),(320467216641864093/250000000000000000),(28899667170880251/250000000000000000),(596888147811774771/200000000000000000),(8453819776093149/1000000000000000000)⟩ ⟨(20279/62400),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_12 (20279/62400) (500240318204760893/500000000000000000) ⟨(324799768019887407/1000000000000000000),(320467216641864093/250000000000000000),(128268335358870611/1000000000000000000),(596888147811774771/200000000000000000),(4690181134663653/500000000000000000)⟩ ⟨(20279/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_12 (20279/62400) (500240318204760893/500000000000000000) ⟨(324799768019887407/1000000000000000000),(320467216641864093/250000000000000000),(142326603265467331/1000000000000000000),(596888147811774771/200000000000000000),(2081690848263709/200000000000000000)⟩ ⟨(20279/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00787410142, Lean charge ≤ 0.00787410142. -/
def b011_13 : PairBlock :=
  ⟨.square (253/780) (16211666547651909/50000000000000000) (161324305194824159/125000000000000000) (500240318204760893/500000000000000000),
   ⟨(157708333333/500000000000), (316666666667/1000000000000), (500000000000000007/500000000000000000), (21/50), (164727/1000000), (329546520036791931/250000000000000000), (1151159987736023/1000000000000000000), 4, 655530559, (163357219103667487/1000000000000000000), 20, [((157708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (757/2400), 700, (393705070862923/50000000000000000)⟩

theorem b011_13_check : b011_13.check r 240 = true := by decide +kernel

def b011_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (139781659712355126927/5000000000000000000000), (21/50), (62500000000000000820364070907/62500000000000000000000000000), (66599019783420719440199268141/50000000000000000000000000000), (326738859760186600243953/200000000000000000000000000000)⟩
theorem b011_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16211666547651909/50000000000000000):ℚ):ℝ)*ℓ + (((161324305194824159/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((253/780):ℚ)*ℓ)) (Real.exp (((757/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (253/780) (757/2400) (3081/25) b011_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (253/780) (757/2400) (3081/25) b011_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16211666547651909/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (253/780) (757/2400) (3081/25) b011_13_w := by decide +kernel
  have ed : ((161324305194824159/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (253/780) (757/2400) (3081/25) b011_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_13 (253/780) (500240318204760893/500000000000000000) ⟨(16211666547651909/50000000000000000),(161324305194824159/125000000000000000),(109741153149873621/1000000000000000000),(1494434877390898483/500000000000000000),(8049241108591417/1000000000000000000)⟩ ⟨(253/780),0,(709533774296628633/1000000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_13 (253/780) (500240318204760893/500000000000000000) ⟨(16211666547651909/50000000000000000),(161324305194824159/125000000000000000),(28899667170880251/250000000000000000),(1494434877390898483/500000000000000000),(8478875329431583/1000000000000000000)⟩ ⟨(253/780),0,(145644713377108607/200000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_13 (253/780) (500240318204760893/500000000000000000) ⟨(16211666547651909/50000000000000000),(161324305194824159/125000000000000000),(128268335358870611/1000000000000000000),(1494434877390898483/500000000000000000),(1881632784541959/200000000000000000)⟩ ⟨(253/780),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_13 (253/780) (500240318204760893/500000000000000000) ⟨(16211666547651909/50000000000000000),(161324305194824159/125000000000000000),(142326603265467331/1000000000000000000),(1494434877390898483/500000000000000000),(10439302968559159/1000000000000000000)⟩ ⟨(253/780),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00995926624, Lean charge ≤ 0.00995926624. -/
def b011_14 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (321328550603702601/1000000000000000000) (244504118059300951/200000000000000000) (500240318204760893/500000000000000000),
   ⟨(149611135363/500000000000), (321007862433/1000000000000), (1000000000000000097/1000000000000000000), (21/50), (85327/500000), (330292836933480777/250000000000000000), (902387688839741/1000000000000000000), 4, 1360882141, (163357141813860913/1000000000000000000), 20, [((149611135363/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (9959266239843727/1000000000000000000)⟩

theorem b011_14_check : b011_14.check r 240 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (147899434046596643883/2000000000000000000000), (21/50), (1000000000000000096580709785951/1000000000000000000000000000000), (332994641820129550098783592899/250000000000000000000000000000), (1786059956816633738802367/1000000000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321328550603702601/1000000000000000000):ℚ):ℝ)*ℓ + (((244504118059300951/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3081/25) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3081/25) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321328550603702601/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3081/25) b011_14_w := by decide +kernel
  have ed : ((244504118059300951/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3081/25) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(50777660662229483/1000000000000000000),(1510006562829380147/500000000000000000),(190128120930519/50000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(12066037381178411/25000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(53453200128648511/1000000000000000000),(1510006562829380147/500000000000000000),(1000731066146037/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(123798441468855659/250000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00725950245, Lean charge ≤ 0.00725950245. -/
def b011_15 : PairBlock :=
  ⟨.square (20201/62400) (64731128243482319/200000000000000000) (649651126200642329/500000000000000000) (500240318204760893/500000000000000000),
   ⟨(158333333333/500000000000), (317916666667/1000000000000), (250000000000000003/250000000000000000), (21/50), (163477/1000000), (329364551788992687/250000000000000000), (1211816070335771/1000000000000000000), 4, 561939909, (81678621969778567/500000000000000000), 20, [((158333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19/60), 700, (3629751227454883/500000000000000000)⟩

theorem b011_15_check : b011_15.check r 240 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (220724158126027475063/10000000000000000000000), (21/50), (1000000000000000011251840034439/1000000000000000000000000000000), (332994971452475103516409054899/250000000000000000000000000000), (1676182508298827863648367/1000000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64731128243482319/200000000000000000):ℚ):ℝ)*ℓ + (((649651126200642329/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20201/62400):ℚ)*ℓ)) (Real.exp (((19/60):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20201/62400) (19/60) (3081/25) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20201/62400) (19/60) (3081/25) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((64731128243482319/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20201/62400) (19/60) (3081/25) b011_15_w := by decide +kernel
  have ed : ((649651126200642329/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20201/62400) (19/60) (3081/25) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_15 (20201/62400) (500240318204760893/500000000000000000) ⟨(64731128243482319/200000000000000000),(649651126200642329/500000000000000000),(128268335358870611/1000000000000000000),(59868280749818163/20000000000000000),(9436732946469137/1000000000000000000)⟩ ⟨(20201/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_15 (20201/62400) (500240318204760893/500000000000000000) ⟨(64731128243482319/200000000000000000),(649651126200642329/500000000000000000),(142326603265467331/1000000000000000000),(59868280749818163/20000000000000000),(523550158515951/50000000000000000)⟩ ⟨(20201/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(69308113435306613/1000000000000000000),(1510006562829380147/500000000000000000),(5190243583827017/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(281935884802348901/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(9125935681514577/125000000000000000),(1510006562829380147/500000000000000000),(1366819172234753/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(57872468683348377/100000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00666848389, Lean charge ≤ 0.00666848389. -/
def b011_16 : PairBlock :=
  ⟨.square (10081/31200) (323066765927678167/1000000000000000000) (52319700127320941/40000000000000000) (500240318204760893/500000000000000000),
   ⟨(158958333333/500000000000), (319166666667/1000000000000), (100000000000000001/100000000000000000), (21/50), (162227/1000000), (329172995402979267/250000000000000000), (1275668199006911/1000000000000000000), 4, 481711275, (163357272911846199/1000000000000000000), 20, [((158958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (763/2400), 700, (1333696778706419/200000000000000000)⟩

theorem b011_16_check : b011_16.check r 240 = true := by decide +kernel

def b011_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (81001771539741116293/5000000000000000000000), (21/50), (7812500000000000075354729407/7812500000000000000000000000), (332994840672817694700054062943/250000000000000000000000000000), (1719775727435099981979019/1000000000000000000000000000000)⟩
theorem b011_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((323066765927678167/1000000000000000000):ℚ):ℝ)*ℓ + (((52319700127320941/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10081/31200):ℚ)*ℓ)) (Real.exp (((763/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10081/31200) (763/2400) (3081/25) b011_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10081/31200) (763/2400) (3081/25) b011_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((323066765927678167/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10081/31200) (763/2400) (3081/25) b011_16_w := by decide +kernel
  have ed : ((52319700127320941/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10081/31200) (763/2400) (3081/25) b011_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_16 (10081/31200) (500240318204760893/500000000000000000) ⟨(323066765927678167/1000000000000000000),(52319700127320941/40000000000000000),(128268335358870611/1000000000000000000),(599614792309114893/200000000000000000),(2366518747268771/250000000000000000)⟩ ⟨(10081/31200),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_16 (10081/31200) (500240318204760893/500000000000000000) ⟨(323066765927678167/1000000000000000000),(52319700127320941/40000000000000000),(142326603265467331/1000000000000000000),(599614792309114893/200000000000000000),(10503561114142731/1000000000000000000)⟩ ⟨(10081/31200),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(23671401108665919/250000000000000000),(1510006562829380147/500000000000000000),(3545337815005713/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(329534049748312189/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(99739518876690593/1000000000000000000),(1510006562829380147/500000000000000000),(3734572853342353/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(338214289172977191/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00610670306, Lean charge ≤ 0.00610670306. -/
def b011_17 : PairBlock :=
  ⟨.square (20123/62400) (80616692852536343/250000000000000000) (1316665395948926031/1000000000000000000) (500240318204760893/500000000000000000),
   ⟨(159583333333/500000000000), (320416666667/1000000000000), (1000000000000000009/1000000000000000000), (21/50), (160977/1000000), (328971345667564959/250000000000000000), (1342884777478347/1000000000000000000), 4, 412936951, (20419663338681141/125000000000000000), 20, [((159583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (383/1200), 700, (244268122358771/40000000000000000)⟩

theorem b011_17_check : b011_17.check r 240 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (103400107042950614443/10000000000000000000000), (21/50), (500000000000000004134161361741/500000000000000000000000000000), (332994706491915948967650325317/250000000000000000000000000000), (1764502694683677449891561/1000000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((80616692852536343/250000000000000000):ℚ):ℝ)*ℓ + (((1316665395948926031/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20123/62400):ℚ)*ℓ)) (Real.exp (((383/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20123/62400) (383/1200) (3081/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20123/62400) (383/1200) (3081/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((80616692852536343/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20123/62400) (383/1200) (3081/25) b011_17_w := by decide +kernel
  have ed : ((1316665395948926031/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20123/62400) (383/1200) (3081/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_17 (20123/62400) (500240318204760893/500000000000000000) ⟨(80616692852536343/250000000000000000),(1316665395948926031/1000000000000000000),(128268335358870611/1000000000000000000),(600569986133768651/200000000000000000),(9496195983255873/1000000000000000000)⟩ ⟨(20123/62400),0,(383546520241894921/500000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_17 (20123/62400) (500240318204760893/500000000000000000) ⟨(80616692852536343/250000000000000000),(1316665395948926031/1000000000000000000),(142326603265467331/1000000000000000000),(600569986133768651/200000000000000000),(2634245845747061/250000000000000000)⟩ ⟨(20123/62400),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(16169397857593589/125000000000000000),(1510006562829380147/500000000000000000),(9686959788689873/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(30813442572491821/40000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(545038447175573/4000000000000000),(1510006562829380147/500000000000000000),(5102004230054151/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(790627446889579893/1000000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_14 (25841947833333333333333378151/80207573333333333333333472000) (500240318204760893/500000000000000000) ⟨(321328550603702601/1000000000000000000),(244504118059300951/200000000000000000),(142326603265467331/1000000000000000000),(1510006562829380147/500000000000000000),(10658344352368061/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(8080372010964467/10000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end
end ClosedCusp.Dyadic237.Exec
