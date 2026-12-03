import S8.RealRows.Dyadic240Plan
import S8.RealRows.Funded240
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic240Prices001
import S8.RealRows.ActualCoupon240J6K4End7MixedD2
import S8.RealRows.ActualCoupon240J6K24End27MixedD2
import S8.RealRows.ActualCoupon240J7K16End19MixedD2
import S8.RealRows.ActualCoupon240J7K36End36MixedD2
import S8.RealRows.ActualCoupon240J8K20End23MixedD2
import S8.RealRows.Dyadic240Prices002
import S8.RealRows.ActualCoupon240J9K12End15MixedD2
import S8.RealRows.ActualCoupon240J9K32End35MixedD2
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s6_0 := job6.block.steps[0]'(by decide +kernel)
theorem s6_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_0 :=
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K0End3D2.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K0End3D2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K0End3D2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K0End3D2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K4End7MixedD2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K4End7MixedD2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K4End7MixedD2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K4End7MixedD2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K8End11D2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K8End11D2.paid pe)
def s6_10 := job6.block.steps[10]'(by decide +kernel)
theorem s6_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_10 :=
  S8FlexTree.price_substep r job6 _ s6_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K8End11D2.paid pe)
def s6_11 := job6.block.steps[11]'(by decide +kernel)
theorem s6_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_11 :=
  S8FlexTree.price_substep r job6 _ s6_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K8End11D2.paid pe)
def s6_12 := job6.block.steps[12]'(by decide +kernel)
theorem s6_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_12 :=
  S8FlexTree.price_substep r job6 _ s6_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K12End15D2.paid pe)
def s6_13 := job6.block.steps[13]'(by decide +kernel)
theorem s6_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_13 :=
  S8FlexTree.price_substep r job6 _ s6_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K12End15D2.paid pe)
def s6_14 := job6.block.steps[14]'(by decide +kernel)
theorem s6_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_14 :=
  S8FlexTree.price_substep r job6 _ s6_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K12End15D2.paid pe)
def s6_15 := job6.block.steps[15]'(by decide +kernel)
theorem s6_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_15 :=
  S8FlexTree.price_substep r job6 _ s6_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K12End15D2.paid pe)
def s6_16 := job6.block.steps[16]'(by decide +kernel)
theorem s6_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_16 :=
  S8FlexTree.price_substep r job6 _ s6_16 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K16End19D2.paid pe)
def s6_17 := job6.block.steps[17]'(by decide +kernel)
theorem s6_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_17 :=
  S8FlexTree.price_substep r job6 _ s6_17 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K16End19D2.paid pe)
def s6_18 := job6.block.steps[18]'(by decide +kernel)
theorem s6_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_18 :=
  S8FlexTree.price_substep r job6 _ s6_18 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K16End19D2.paid pe)
def s6_19 := job6.block.steps[19]'(by decide +kernel)
theorem s6_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_19 :=
  S8FlexTree.price_substep r job6 _ s6_19 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K16End19D2.paid pe)
def s6_20 := job6.block.steps[20]'(by decide +kernel)
theorem s6_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_20 :=
  S8FlexTree.price_substep r job6 _ s6_20 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K20End23D2.paid pe)
def s6_21 := job6.block.steps[21]'(by decide +kernel)
theorem s6_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_21 :=
  S8FlexTree.price_substep r job6 _ s6_21 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K20End23D2.paid pe)
def s6_22 := job6.block.steps[22]'(by decide +kernel)
theorem s6_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_22 :=
  S8FlexTree.price_substep r job6 _ s6_22 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K20End23D2.paid pe)
def s6_23 := job6.block.steps[23]'(by decide +kernel)
theorem s6_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_23 :=
  S8FlexTree.price_substep r job6 _ s6_23 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K20End23D2.paid pe)
def s6_24 := job6.block.steps[24]'(by decide +kernel)
theorem s6_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_24 :=
  S8FlexTree.price_substep r job6 _ s6_24 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K24End27MixedD2.paid pe)
def s6_25 := job6.block.steps[25]'(by decide +kernel)
theorem s6_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_25 :=
  S8FlexTree.price_substep r job6 _ s6_25 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K24End27MixedD2.paid pe)
def s6_26 := job6.block.steps[26]'(by decide +kernel)
theorem s6_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_26 :=
  S8FlexTree.price_substep r job6 _ s6_26 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K24End27MixedD2.paid pe)
def s6_27 := job6.block.steps[27]'(by decide +kernel)
theorem s6_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_27 :=
  S8FlexTree.price_substep r job6 _ s6_27 context.adm context.deg (by decide +kernel) (ActualCoupon240J6K24End27MixedD2.paid pe)
def s6_28 := job6.block.steps[28]'(by decide +kernel)
theorem s6_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_28 :=
  S8FlexTree.price_substep r job6 _ s6_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K28End31D2.paid pe)
def s6_29 := job6.block.steps[29]'(by decide +kernel)
theorem s6_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_29 :=
  S8FlexTree.price_substep r job6 _ s6_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K28End31D2.paid pe)
def s6_30 := job6.block.steps[30]'(by decide +kernel)
theorem s6_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_30 :=
  S8FlexTree.price_substep r job6 _ s6_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K28End31D2.paid pe)
def s6_31 := job6.block.steps[31]'(by decide +kernel)
theorem s6_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_31 :=
  S8FlexTree.price_substep r job6 _ s6_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K28End31D2.paid pe)
def s6_32 := job6.block.steps[32]'(by decide +kernel)
theorem s6_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_32 :=
  S8FlexTree.price_substep r job6 _ s6_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K32End35D2.paid pe)
def s6_33 := job6.block.steps[33]'(by decide +kernel)
theorem s6_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_33 :=
  S8FlexTree.price_substep r job6 _ s6_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K32End35D2.paid pe)
def s6_34 := job6.block.steps[34]'(by decide +kernel)
theorem s6_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_34 :=
  S8FlexTree.price_substep r job6 _ s6_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K32End35D2.paid pe)
def s6_35 := job6.block.steps[35]'(by decide +kernel)
theorem s6_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_35 :=
  S8FlexTree.price_substep r job6 _ s6_35 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ6K32End35D2.paid pe)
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
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.0874353038, Lean charge ≤ 0.0874353038. -/
def b007_0 : PairBlock :=
  ⟨.square (680490993833333333333334511499/1924981760000000000000003328000) (83370178013656427/250000000000000000) (804261768830828947/1000000000000000000) (100043630728189131/100000000000000000),
   ⟨(123740745211/500000000000), (64593571569/250000000000), (500000000000019297/500000000000000000), (21/50), (227841/1000000), (166385246073516951/125000000000000000), (38251308827683/500000000000000000), 4, 2233423665325, (163357070027035903/1000000000000000000), 20, [((51933/200000), (48056545658421179/1000000000000000000)), ((4438/15625), (137751114831692807/1000000000000000000)), ((308399/1000000), (220058606103383043/1000000000000000000))]⟩,
   (79399559166666666666666803467/320830293333333333333333888000), 700, (87435303794325697/1000000000000000000)⟩

theorem b007_0_check : b007_0.check r 244 = true := by decide +kernel

def b007_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (713124603927812678063/2000000000000000000000), (21/50), (500000000000019296798661338769/500000000000000000000000000000), (13319950736302278329388890217/10000000000000000000000000000), (16421232573890203703261/40000000000000000000000000000)⟩
theorem b007_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83370178013656427/250000000000000000):ℚ):ℝ)*ℓ + (((804261768830828947/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((680490993833333333333334511499/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((79399559166666666666666803467/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (624/5) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (624/5) b007_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (624/5) b007_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83370178013656427/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (624/5) b007_0_w := by decide +kernel
  have ed : ((804261768830828947/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (680490993833333333333334511499/1924981760000000000000003328000) (79399559166666666666666803467/320830293333333333333333888000) (624/5) b007_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  LocalHeight.absolute pe context job7 s7_0 b007_0 (680490993833333333333334511499/1924981760000000000000003328000) (100043630728189131/100000000000000000) ⟨(83370178013656427/250000000000000000),(804261768830828947/1000000000000000000),(1886012237513227/200000000000000000),(294273896746518561/100000000000000000),(41552007939387/62500000000000000)⟩ ⟨(680490993833333333333334511499/1924981760000000000000003328000),0,(25998936401793479/125000000000000000),(1000000),(5)⟩
    b007_0_check rfl (b007_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K0End3D2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K0End3D2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K0End3D2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K4End7D2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K4End7D2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K4End7D2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K4End7D2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K8End11D2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K8End11D2.paid pe)
def s7_10 := job7.block.steps[10]'(by decide +kernel)
theorem s7_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_10 :=
  S8FlexTree.price_substep r job7 _ s7_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K8End11D2.paid pe)
def s7_11 := job7.block.steps[11]'(by decide +kernel)
theorem s7_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_11 :=
  S8FlexTree.price_substep r job7 _ s7_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K8End11D2.paid pe)
def s7_12 := job7.block.steps[12]'(by decide +kernel)
theorem s7_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_12 :=
  S8FlexTree.price_substep r job7 _ s7_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K12End15D2.paid pe)
def s7_13 := job7.block.steps[13]'(by decide +kernel)
theorem s7_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_13 :=
  S8FlexTree.price_substep r job7 _ s7_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K12End15D2.paid pe)
def s7_14 := job7.block.steps[14]'(by decide +kernel)
theorem s7_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_14 :=
  S8FlexTree.price_substep r job7 _ s7_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K12End15D2.paid pe)
def s7_15 := job7.block.steps[15]'(by decide +kernel)
theorem s7_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_15 :=
  S8FlexTree.price_substep r job7 _ s7_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K12End15D2.paid pe)
def s7_16 := job7.block.steps[16]'(by decide +kernel)
theorem s7_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_16 :=
  S8FlexTree.price_substep r job7 _ s7_16 context.adm context.deg (by decide +kernel) (ActualCoupon240J7K16End19MixedD2.paid pe)
def s7_17 := job7.block.steps[17]'(by decide +kernel)
theorem s7_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_17 :=
  S8FlexTree.price_substep r job7 _ s7_17 context.adm context.deg (by decide +kernel) (ActualCoupon240J7K16End19MixedD2.paid pe)
def s7_18 := job7.block.steps[18]'(by decide +kernel)
theorem s7_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_18 :=
  S8FlexTree.price_substep r job7 _ s7_18 context.adm context.deg (by decide +kernel) (ActualCoupon240J7K16End19MixedD2.paid pe)
def s7_19 := job7.block.steps[19]'(by decide +kernel)
theorem s7_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_19 :=
  S8FlexTree.price_substep r job7 _ s7_19 context.adm context.deg (by decide +kernel) (ActualCoupon240J7K16End19MixedD2.paid pe)
def s7_20 := job7.block.steps[20]'(by decide +kernel)
theorem s7_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_20 :=
  S8FlexTree.price_substep r job7 _ s7_20 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K20End23D2.paid pe)
def s7_21 := job7.block.steps[21]'(by decide +kernel)
theorem s7_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_21 :=
  S8FlexTree.price_substep r job7 _ s7_21 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K20End23D2.paid pe)
def s7_22 := job7.block.steps[22]'(by decide +kernel)
theorem s7_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_22 :=
  S8FlexTree.price_substep r job7 _ s7_22 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K20End23D2.paid pe)
def s7_23 := job7.block.steps[23]'(by decide +kernel)
theorem s7_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_23 :=
  S8FlexTree.price_substep r job7 _ s7_23 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K20End23D2.paid pe)
def s7_24 := job7.block.steps[24]'(by decide +kernel)
theorem s7_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_24 :=
  S8FlexTree.price_substep r job7 _ s7_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K24End27D2.paid pe)
def s7_25 := job7.block.steps[25]'(by decide +kernel)
theorem s7_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_25 :=
  S8FlexTree.price_substep r job7 _ s7_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K24End27D2.paid pe)
def s7_26 := job7.block.steps[26]'(by decide +kernel)
theorem s7_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_26 :=
  S8FlexTree.price_substep r job7 _ s7_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K24End27D2.paid pe)
def s7_27 := job7.block.steps[27]'(by decide +kernel)
theorem s7_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_27 :=
  S8FlexTree.price_substep r job7 _ s7_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K24End27D2.paid pe)
def s7_28 := job7.block.steps[28]'(by decide +kernel)
theorem s7_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_28 :=
  S8FlexTree.price_substep r job7 _ s7_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K28End31D2.paid pe)
def s7_29 := job7.block.steps[29]'(by decide +kernel)
theorem s7_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_29 :=
  S8FlexTree.price_substep r job7 _ s7_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K28End31D2.paid pe)
def s7_30 := job7.block.steps[30]'(by decide +kernel)
theorem s7_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_30 :=
  S8FlexTree.price_substep r job7 _ s7_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K28End31D2.paid pe)
def s7_31 := job7.block.steps[31]'(by decide +kernel)
theorem s7_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_31 :=
  S8FlexTree.price_substep r job7 _ s7_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K28End31D2.paid pe)
def s7_32 := job7.block.steps[32]'(by decide +kernel)
theorem s7_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_32 :=
  S8FlexTree.price_substep r job7 _ s7_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K32End35D2.paid pe)
def s7_33 := job7.block.steps[33]'(by decide +kernel)
theorem s7_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_33 :=
  S8FlexTree.price_substep r job7 _ s7_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K32End35D2.paid pe)
def s7_34 := job7.block.steps[34]'(by decide +kernel)
theorem s7_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_34 :=
  S8FlexTree.price_substep r job7 _ s7_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K32End35D2.paid pe)
def s7_35 := job7.block.steps[35]'(by decide +kernel)
theorem s7_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_35 :=
  S8FlexTree.price_substep r job7 _ s7_35 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ7K32End35D2.paid pe)
def s7_36 := job7.block.steps[36]'(by decide +kernel)
theorem s7_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_36 :=
  S8FlexTree.price_substep r job7 _ s7_36 context.adm context.deg (by decide +kernel) (ActualCoupon240J7K36End36MixedD2.paid pe)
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
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K8End11D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K8End11D2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K8End11D2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K8End11D2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K12End15D2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K12End15D2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K12End15D2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K12End15D2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K16End19D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K16End19D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K16End19D2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K16End19D2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (ActualCoupon240J8K20End23MixedD2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (ActualCoupon240J8K20End23MixedD2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (ActualCoupon240J8K20End23MixedD2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (ActualCoupon240J8K20End23MixedD2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K24End27D2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K24End27D2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K24End27D2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K24End27D2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K28End31D2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K28End31D2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K28End31D2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K28End31D2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K32End34D2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K32End34D2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ8K32End34D2.paid pe)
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
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K0End3D2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K8End11D2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K8End11D2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K8End11D2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K8End11D2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K12End15MixedD2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K12End15MixedD2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K12End15MixedD2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K12End15MixedD2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K16End19D2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K16End19D2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K16End19D2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K16End19D2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K20End23D2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K20End23D2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K20End23D2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K20End23D2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K24End27D2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K24End27D2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K24End27D2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K24End27D2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K28End31D2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K28End31D2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K28End31D2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K28End31D2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K32End35MixedD2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K32End35MixedD2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K32End35MixedD2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (ActualCoupon240J9K32End35MixedD2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K36End39D2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K36End39D2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K36End39D2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K36End39D2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K40End43D2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K40End43D2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K40End43D2.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Dyadic240PriceJ9K40End43D2.paid pe)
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
end
end ClosedCusp.Dyadic240.Exec
