import S8.RealRows.Dyadic244Plan
import S8.RealRows.Funded244
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic244Prices001
import S8.RealRows.Dyadic244Prices002
import S8.RealRows.Dyadic244Prices003
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K8End11D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K8End11D2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K8End11D2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K8End11D2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K12End15D2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K12End15D2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K12End15D2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K12End15D2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K16End19D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K16End19D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K16End19D2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K16End19D2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K20End23D2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K20End23D2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K20End23D2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K20End23D2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K24End27D2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K24End27D2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K24End27D2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K24End27D2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K28End31D2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K28End31D2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K28End31D2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K28End31D2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K32End34D2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K32End34D2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  S8FlexTree.price_substep r job8 _ s8_34 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ8K32End34D2.paid pe)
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
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0449327719, Lean charge ≤ 0.0449327719. -/
def b009_3 : PairBlock :=
  ⟨.square (328450753166666666666667235687/962490880000000000000001664000) (83096666731068439/250000000000000000) (981345450408286139/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(16829192633/62500000000), (141441538473/500000000000), (500000000000000727/500000000000000000), (21/50), (102347/500000), (332478384214743813/250000000000000000), (173871928418729/1000000000000000000), 4, 190244270957, (163357070497096379/1000000000000000000), 20, [((275777/1000000), (5972202680442407/250000000000000000)), ((288797/1000000), (70020261756701287/1000000000000000000)), ((150909/500000), (57060214652980897/500000000000000000))]⟩,
   (259167110833333333333333779401/962490880000000000000001664000), 700, (44932771928186059/1000000000000000000)⟩

theorem b009_3_check : b009_3.check r 247 = true := by decide +kernel

def b009_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1184569216098423890403/5000000000000000000000), (21/50), (125000000000000181722854988941/125000000000000000000000000000), (41624797689418035742888031547/31250000000000000000000000000), (67436860654752370656151/125000000000000000000000000000)⟩
theorem b009_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83096666731068439/250000000000000000):ℚ):ℝ)*ℓ + (((981345450408286139/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((328450753166666666666667235687/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((259167110833333333333333779401/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3172/25) b009_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3172/25) b009_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83096666731068439/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3172/25) b009_3_w := by decide +kernel
  have ed : ((981345450408286139/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3172/25) b009_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  LocalHeight.absolute pe context job9 s9_0 b009_3 (328450753166666666666667235687/962490880000000000000001664000) (200076699567526591/200000000000000000) ⟨(83096666731068439/250000000000000000),(981345450408286139/1000000000000000000),(4694139584734433/1000000000000000000),(2940941506257334377/1000000000000000000),(323744795086371/1000000000000000000)⟩ ⟨(328450753166666666666667235687/962490880000000000000001664000),0,(1834325173239367/12500000000000000),(1000000),(5)⟩
    b009_3_check rfl (b009_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K8End11D2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K8End11D2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K8End11D2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K8End11D2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K12End15D2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K12End15D2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K12End15D2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K12End15D2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K16End19D2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K16End19D2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K16End19D2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K16End19D2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K20End23D2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K20End23D2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K20End23D2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K20End23D2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K24End27D2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K24End27D2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K24End27D2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K24End27D2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K28End31D2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K28End31D2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K28End31D2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K28End31D2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K32End35D2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K32End35D2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K32End35D2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K32End35D2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K36End39D2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K36End39D2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K36End39D2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K36End39D2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K40End43D2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K40End43D2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K40End43D2.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ9K40End43D2.paid pe)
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
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0261579249, Lean charge ≤ 0.0261579249. -/
def b010_4 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (328869148082297039/1000000000000000000) (545107807661919081/500000000000000000) (200076699567526591/200000000000000000),
   ⟨(56576615389/200000000000), (299222270727/1000000000000), (1000000000000000259/1000000000000000000), (21/50), (47429/250000), (332017204737754167/250000000000000000), (327598420748611/1000000000000000000), 4, 28442947620, (163357073420076213/1000000000000000000), 20, [((142881/500000), (5062819972141347/500000000000000000)), ((291521/1000000), (3007838776254903/100000000000000000)), ((297279/1000000), (49637435188199881/1000000000000000000))]⟩,
   (136136190833333333333333567513/481245440000000000000000832000), 700, (817435152355407/31250000000000000)⟩

theorem b010_4_check : b010_4.check r 247 = true := by decide +kernel

def b010_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (408381411055018199193/2500000000000000000000), (21/50), (12500000000000003229412513533/12500000000000000000000000000), (166498856764251510676745269821/125000000000000000000000000000), (381078582829774418243393/500000000000000000000000000000)⟩
theorem b010_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328869148082297039/1000000000000000000):ℚ):ℝ)*ℓ + (((545107807661919081/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((136136190833333333333333567513/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3172/25) b010_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3172/25) b010_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328869148082297039/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3172/25) b010_4_w := by decide +kernel
  have ed : ((545107807661919081/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3172/25) b010_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_4 (40073448833333333333333402789/120311360000000000000000208000) (200076699567526591/200000000000000000) ⟨(328869148082297039/1000000000000000000),(545107807661919081/500000000000000000),(230807617645311/100000000000000000),(1482108228273692819/500000000000000000),(80850976421083/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(102899527950819409/1000000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K8End11D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K8End11D2.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K8End11D2.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K8End11D2.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  S8FlexTree.price_substep r job10 _ s10_12 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K12End15D2.paid pe)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  S8FlexTree.price_substep r job10 _ s10_13 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K12End15D2.paid pe)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  S8FlexTree.price_substep r job10 _ s10_14 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K12End15D2.paid pe)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  S8FlexTree.price_substep r job10 _ s10_15 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K12End15D2.paid pe)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  S8FlexTree.price_substep r job10 _ s10_16 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K16End19D2.paid pe)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  S8FlexTree.price_substep r job10 _ s10_17 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K16End19D2.paid pe)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  S8FlexTree.price_substep r job10 _ s10_18 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K16End19D2.paid pe)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  S8FlexTree.price_substep r job10 _ s10_19 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K16End19D2.paid pe)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  S8FlexTree.price_substep r job10 _ s10_20 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K20End23D2.paid pe)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  S8FlexTree.price_substep r job10 _ s10_21 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K20End23D2.paid pe)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  S8FlexTree.price_substep r job10 _ s10_22 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K20End23D2.paid pe)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  S8FlexTree.price_substep r job10 _ s10_23 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K20End23D2.paid pe)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  S8FlexTree.price_substep r job10 _ s10_24 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K24End27D2.paid pe)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  S8FlexTree.price_substep r job10 _ s10_25 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K24End27D2.paid pe)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  S8FlexTree.price_substep r job10 _ s10_26 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K24End27D2.paid pe)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  S8FlexTree.price_substep r job10 _ s10_27 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K24End27D2.paid pe)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  S8FlexTree.price_substep r job10 _ s10_28 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K28End31D2.paid pe)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  S8FlexTree.price_substep r job10 _ s10_29 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K28End31D2.paid pe)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  S8FlexTree.price_substep r job10 _ s10_30 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K28End31D2.paid pe)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  S8FlexTree.price_substep r job10 _ s10_31 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K28End31D2.paid pe)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  S8FlexTree.price_substep r job10 _ s10_32 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K32End35D2.paid pe)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  S8FlexTree.price_substep r job10 _ s10_33 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K32End35D2.paid pe)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  S8FlexTree.price_substep r job10 _ s10_34 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K32End35D2.paid pe)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  S8FlexTree.price_substep r job10 _ s10_35 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K32End35D2.paid pe)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  S8FlexTree.price_substep r job10 _ s10_36 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K36End39D2.paid pe)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  S8FlexTree.price_substep r job10 _ s10_37 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K36End39D2.paid pe)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  S8FlexTree.price_substep r job10 _ s10_38 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K36End39D2.paid pe)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  S8FlexTree.price_substep r job10 _ s10_39 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K36End39D2.paid pe)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  S8FlexTree.price_substep r job10 _ s10_40 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K40End43D2.paid pe)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  S8FlexTree.price_substep r job10 _ s10_41 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K40End43D2.paid pe)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  S8FlexTree.price_substep r job10 _ s10_42 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K40End43D2.paid pe)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  S8FlexTree.price_substep r job10 _ s10_43 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K40End43D2.paid pe)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  S8FlexTree.price_substep r job10 _ s10_44 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K44End47D2.paid pe)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  S8FlexTree.price_substep r job10 _ s10_45 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K44End47D2.paid pe)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  S8FlexTree.price_substep r job10 _ s10_46 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K44End47D2.paid pe)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  S8FlexTree.price_substep r job10 _ s10_47 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K44End47D2.paid pe)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  S8FlexTree.price_substep r job10 _ s10_48 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K48End51D2.paid pe)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  S8FlexTree.price_substep r job10 _ s10_49 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K48End51D2.paid pe)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_4 (40073448833333333333333402789/120311360000000000000000208000) (200076699567526591/200000000000000000) ⟨(328869148082297039/1000000000000000000),(545107807661919081/500000000000000000),(11648636204537401/100000000000000000),(1482108228273692819/500000000000000000),(8160940446585463/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(365507134614360971/500000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  S8FlexTree.price_substep r job10 _ s10_51 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K48End51D2.paid pe)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  S8FlexTree.price_substep r job10 _ s10_52 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ10K52End53D2.paid pe)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  LocalHeight.absolute pe context job10 s10_53 b010_4 (40073448833333333333333402789/120311360000000000000000208000) (200076699567526591/200000000000000000) ⟨(328869148082297039/1000000000000000000),(545107807661919081/500000000000000000),(18296008072070863/125000000000000000),(1482108228273692819/500000000000000000),(5127214196225191/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b010_4_check rfl (b010_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K0End3D2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic244PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0159099441, Lean charge ≤ 0.0159099441. -/
def b011_5 : PairBlock :=
  ⟨.square (20669/62400) (65965981660253903/200000000000000000) (238719111944786173/200000000000000000) (200076699567526591/200000000000000000),
   ⟨(150833333333/500000000000), (302916666667/1000000000000), (125000000000000003/125000000000000000), (21/50), (178477/1000000), (331419122117905881/250000000000000000), (526959294031373/1000000000000000000), 4, 6833902748, (81678542143693911/500000000000000000), 20, [((150833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (181/600), 700, (15909944119491793/1000000000000000000)⟩

theorem b011_5_check : b011_5.check r 247 = true := by decide +kernel

def b011_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (467511709023224023211/5000000000000000000000), (21/50), (62500000000000001489553312863/62500000000000000000000000000), (332997527736920340040417950069/250000000000000000000000000000), (824087693219986527349977/1000000000000000000000000000000)⟩
theorem b011_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((65965981660253903/200000000000000000):ℚ):ℝ)*ℓ + (((238719111944786173/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20669/62400):ℚ)*ℓ)) (Real.exp (((181/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20669/62400) (181/600) (3172/25) b011_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20669/62400) (181/600) (3172/25) b011_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((65965981660253903/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20669/62400) (181/600) (3172/25) b011_5_w := by decide +kernel
  have ed : ((238719111944786173/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20669/62400) (181/600) (3172/25) b011_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_5 (20669/62400) (200076699567526591/200000000000000000) ⟨(65965981660253903/200000000000000000),(238719111944786173/200000000000000000),(112004730415973201/1000000000000000000),(92149475429610849/31250000000000000),(7765034946440223/1000000000000000000)⟩ ⟨(20669/62400),0,(179203506995304947/250000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_5 (20669/62400) (200076699567526591/200000000000000000) ⟨(65965981660253903/200000000000000000),(238719111944786173/200000000000000000),(59081071408005367/500000000000000000),(92149475429610849/31250000000000000),(8191914438836351/1000000000000000000)⟩ ⟨(20669/62400),0,(736253703437418733/1000000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_5 (20669/62400) (200076699567526591/200000000000000000) ⟨(65965981660253903/200000000000000000),(238719111944786173/200000000000000000),(131511079952220681/1000000000000000000),(92149475429610849/31250000000000000),(9117366095882807/1000000000000000000)⟩ ⟨(20669/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_5 (20669/62400) (200076699567526591/200000000000000000) ⟨(65965981660253903/200000000000000000),(238719111944786173/200000000000000000),(18296008072070863/125000000000000000),(92149475429610849/31250000000000000),(10147367278675003/1000000000000000000)⟩ ⟨(20669/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_5_check rfl (b011_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0149781114, Lean charge ≤ 0.0149781114. -/
def b011_6 : PairBlock :=
  ⟨.square (2063/6240) (329379870103241537/1000000000000000000) (1202510583420648391/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (1000000000000000021/1000000000000000000), (21/50), (177227/1000000), (331333297737590571/250000000000000000), (555567420803143/1000000000000000000), 4, 5831626346, (163357086745824191/1000000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (14978111439413083/1000000000000000000)⟩

theorem b011_6_check : b011_6.check r 247 = true := by decide +kernel

def b011_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (10000000000000000203374701991/10000000000000000000000000000), (166498730757697125587837631/125000000000000000000000000), (423080767624804054123/500000000000000000000000000)⟩
theorem b011_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379870103241537/1000000000000000000):ℚ):ℝ)*ℓ + (((1202510583420648391/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (3172/25) b011_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (3172/25) b011_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379870103241537/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (3172/25) b011_6_w := by decide +kernel
  have ed : ((1202510583420648391/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (3172/25) b011_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_6 (2063/6240) (200076699567526591/200000000000000000) ⟨(329379870103241537/1000000000000000000),(1202510583420648391/1000000000000000000),(112004730415973201/1000000000000000000),(2952096617367583947/1000000000000000000),(389122502035401/50000000000000000)⟩ ⟨(2063/6240),0,(179203506995304947/250000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_6 (2063/6240) (200076699567526591/200000000000000000) ⟨(329379870103241537/1000000000000000000),(1202510583420648391/1000000000000000000),(59081071408005367/500000000000000000),(2952096617367583947/1000000000000000000),(2052571730125483/250000000000000000)⟩ ⟨(2063/6240),0,(736253703437418733/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_6 (2063/6240) (200076699567526591/200000000000000000) ⟨(329379870103241537/1000000000000000000),(1202510583420648391/1000000000000000000),(131511079952220681/1000000000000000000),(2952096617367583947/1000000000000000000),(913781414165839/100000000000000000)⟩ ⟨(2063/6240),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_6 (2063/6240) (200076699567526591/200000000000000000) ⟨(329379870103241537/1000000000000000000),(1202510583420648391/1000000000000000000),(18296008072070863/125000000000000000),(2952096617367583947/1000000000000000000),(508506268392307/50000000000000000)⟩ ⟨(2063/6240),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.014072173, Lean charge ≤ 0.014072173. -/
def b011_7 : PairBlock :=
  ⟨.square (20591/62400) (164458930993034949/500000000000000000) (1211405684786969083/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (500000000000000009/500000000000000000), (21/50), (175977/1000000), (331242814032010521/250000000000000000), (585728655996493/1000000000000000000), 4, 4976346180, (163357089626789837/1000000000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (1407217302776667/100000000000000000)⟩

theorem b011_7_check : b011_7.check r 247 = true := by decide +kernel

def b011_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (15625000000000000271167633339/15625000000000000000000000000), (332997393520072099256045031981/250000000000000000000000000000), (868826642633581318322673/1000000000000000000000000000000)⟩
theorem b011_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164458930993034949/500000000000000000):ℚ):ℝ)*ℓ + (((1211405684786969083/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (3172/25) b011_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (3172/25) b011_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164458930993034949/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (3172/25) b011_7_w := by decide +kernel
  have ed : ((1211405684786969083/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (3172/25) b011_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_7 (20591/62400) (200076699567526591/200000000000000000) ⟨(164458930993034949/500000000000000000),(1211405684786969083/1000000000000000000),(112004730415973201/1000000000000000000),(92360105792325941/31250000000000000),(1950120681753109/250000000000000000)⟩ ⟨(20591/62400),0,(179203506995304947/250000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_7 (20591/62400) (200076699567526591/200000000000000000) ⟨(164458930993034949/500000000000000000),(1211405684786969083/1000000000000000000),(59081071408005367/500000000000000000),(92360105792325941/31250000000000000),(8229310946063577/1000000000000000000)⟩ ⟨(20591/62400),0,(736253703437418733/1000000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_7 (20591/62400) (200076699567526591/200000000000000000) ⟨(164458930993034949/500000000000000000),(1211405684786969083/1000000000000000000),(131511079952220681/1000000000000000000),(92360105792325941/31250000000000000),(1831797467425091/200000000000000000)⟩ ⟨(20591/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_7 (20591/62400) (200076699567526591/200000000000000000) ⟨(164458930993034949/500000000000000000),(1211405684786969083/1000000000000000000),(18296008072070863/125000000000000000),(92360105792325941/31250000000000000),(2038738105570093/200000000000000000)⟩ ⟨(20591/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0132039173, Lean charge ≤ 0.0132039173. -/
def b011_8 : PairBlock :=
  ⟨.square (2569/7800) (164221979826294477/500000000000000000) (152535136306401327/125000000000000000) (200076699567526591/200000000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (200000000000000003/200000000000000000), (21/50), (174727/1000000), (165573709025379417/125000000000000000), (308763658206861/500000000000000000), 4, 4246503434, (40839273250726123/250000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (13203917341009941/1000000000000000000)⟩

theorem b011_8_check : b011_8.check r 247 = true := by decide +kernel

def b011_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (25000000000000000370236071067/25000000000000000000000000000), (332997323703441350832440812227/250000000000000000000000000000), (892098852883055853062591/1000000000000000000000000000000)⟩
theorem b011_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164221979826294477/500000000000000000):ℚ):ℝ)*ℓ + (((152535136306401327/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (3172/25) b011_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (3172/25) b011_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164221979826294477/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (3172/25) b011_8_w := by decide +kernel
  have ed : ((152535136306401327/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (3172/25) b011_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_8 (2569/7800) (200076699567526591/200000000000000000) ⟨(164221979826294477/500000000000000000),(152535136306401327/125000000000000000),(112004730415973201/1000000000000000000),(2959063603494209753/1000000000000000000),(3909567761282691/500000000000000000)⟩ ⟨(2569/7800),0,(179203506995304947/250000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_8 (2569/7800) (200076699567526591/200000000000000000) ⟨(164221979826294477/500000000000000000),(152535136306401327/125000000000000000),(59081071408005367/500000000000000000),(2959063603494209753/1000000000000000000),(8248989171115853/1000000000000000000)⟩ ⟨(2569/7800),0,(736253703437418733/1000000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_8 (2569/7800) (200076699567526591/200000000000000000) ⟨(164221979826294477/500000000000000000),(152535136306401327/125000000000000000),(131511079952220681/1000000000000000000),(2959063603494209753/1000000000000000000),(4590444318942339/500000000000000000)⟩ ⟨(2569/7800),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_8 (2569/7800) (200076699567526591/200000000000000000) ⟨(164221979826294477/500000000000000000),(152535136306401327/125000000000000000),(18296008072070863/125000000000000000),(2959063603494209753/1000000000000000000),(10218066048186861/1000000000000000000)⟩ ⟨(2569/7800),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.012359525, Lean charge ≤ 0.012359525. -/
def b011_9 : PairBlock :=
  ⟨.square (20513/62400) (163979118942548941/500000000000000000) (7682106403855223/6250000000000000) (200076699567526591/200000000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (1000000000000000013/1000000000000000000), (21/50), (173477/1000000), (66209368622197563/50000000000000000), (130210459267479/200000000000000000), 4, 3623701158, (163357096959268981/1000000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (2471904994989343/200000000000000000)⟩

theorem b011_9_check : b011_9.check r 247 = true := by decide +kernel

def b011_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (1000000000000000012637454794223/1000000000000000000000000000000), (66599450403343362317952366519/50000000000000000000000000000), (183198885545894015877827/200000000000000000000000000000)⟩
theorem b011_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163979118942548941/500000000000000000):ℚ):ℝ)*ℓ + (((7682106403855223/6250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (3172/25) b011_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (3172/25) b011_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163979118942548941/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (3172/25) b011_9_w := by decide +kernel
  have ed : ((7682106403855223/6250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (3172/25) b011_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_9 (20513/62400) (200076699567526591/200000000000000000) ⟨(163979118942548941/500000000000000000),(7682106403855223/6250000000000000),(112004730415973201/1000000000000000000),(185169836707680487/62500000000000000),(3919205586424829/500000000000000000)⟩ ⟨(20513/62400),0,(179203506995304947/250000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_9 (20513/62400) (200076699567526591/200000000000000000) ⟨(163979118942548941/500000000000000000),(7682106403855223/6250000000000000),(59081071408005367/500000000000000000),(185169836707680487/62500000000000000),(2067331123018327/250000000000000000)⟩ ⟨(20513/62400),0,(736253703437418733/1000000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_9 (20513/62400) (200076699567526591/200000000000000000) ⟨(163979118942548941/500000000000000000),(7682106403855223/6250000000000000),(131511079952220681/1000000000000000000),(185169836707680487/62500000000000000),(9203521267562477/1000000000000000000)⟩ ⟨(20513/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_9 (20513/62400) (200076699567526591/200000000000000000) ⟨(163979118942548941/500000000000000000),(7682106403855223/6250000000000000),(18296008072070863/125000000000000000),(185169836707680487/62500000000000000),(640203469791199/62500000000000000)⟩ ⟨(20513/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00932496626, Lean charge ≤ 0.00932496626. -/
def b011_10 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (321328566688310353/1000000000000000000) (1222528561754607409/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(149611135363/500000000000), (321007862433/1000000000000), (1000000000000000033/1000000000000000000), (21/50), (85327/500000), (330799155696668019/250000000000000000), (733614767777327/1000000000000000000), 4, 2532770297, (16335710857854353/100000000000000000), 20, [((149611135363/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (9324966264321849/1000000000000000000)⟩

theorem b011_10_check : b011_10.check r 247 = true := by decide +kernel

def b011_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (147899434046596643883/2000000000000000000000), (21/50), (500000000000000016249510473561/500000000000000000000000000000), (332996375550393046690414226439/250000000000000000000000000000), (1208149868984436528591187/1000000000000000000000000000000)⟩
theorem b011_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321328566688310353/1000000000000000000):ℚ):ℝ)*ℓ + (((1222528561754607409/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3172/25) b011_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3172/25) b011_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321328566688310353/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3172/25) b011_10_w := by decide +kernel
  have ed : ((1222528561754607409/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3172/25) b011_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(5501216604582997/1000000000000000000),(3022546516738725201/1000000000000000000),(400692767363871/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(31772228814052691/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(115997450084091/20000000000000000),(3022546516738725201/1000000000000000000),(52805750325557/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(163116365726529387/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0115498703, Lean charge ≤ 0.0115498703. -/
def b011_11 : PairBlock :=
  ⟨.square (10237/31200) (327460770559777793/1000000000000000000) (1237973709104308721/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (1000000000000000011/1000000000000000000), (21/50), (172227/1000000), (165470404025943807/125000000000000000), (343198658018731/500000000000000000), 4, 3092240543, (16335710159561033/100000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (2887467581720219/250000000000000000)⟩

theorem b011_11_check : b011_11.check r 247 = true := by decide +kernel

def b011_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (1000000000000000010784015669771/1000000000000000000000000000000), (332997178409806537116339079203/250000000000000000000000000000), (940530064487627886973599/1000000000000000000000000000000)⟩
theorem b011_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327460770559777793/1000000000000000000):ℚ):ℝ)*ℓ + (((1237973709104308721/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (3172/25) b011_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (3172/25) b011_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327460770559777793/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (3172/25) b011_11_w := by decide +kernel
  have ed : ((1237973709104308721/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (3172/25) b011_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_11 (10237/31200) (200076699567526591/200000000000000000) ⟨(327460770559777793/1000000000000000000),(1237973709104308721/1000000000000000000),(131511079952220681/1000000000000000000),(1483242441003963363/500000000000000000),(92268887184373/10000000000000000)⟩ ⟨(10237/31200),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_11 (10237/31200) (200076699567526591/200000000000000000) ⟨(327460770559777793/1000000000000000000),(1237973709104308721/1000000000000000000),(18296008072070863/125000000000000000),(1483242441003963363/500000000000000000),(10269262820073303/1000000000000000000)⟩ ⟨(10237/31200),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(7554695334794619/1000000000000000000),(3022546516738725201/1000000000000000000),(550262241586331/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(93082233382416549/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(1991208168090259/250000000000000000),(3022546516738725201/1000000000000000000),(23205418542653/40000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(191151029559914971/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0107678903, Lean charge ≤ 0.0107678903. -/
def b011_12 : PairBlock :=
  ⟨.square (4087/12480) (81737907665219063/250000000000000000) (623395681696189209/500000000000000000) (200076699567526591/200000000000000000),
   ⟨(154583333333/500000000000), (310416666667/1000000000000), (100000000000000001/100000000000000000), (21/50), (170977/1000000), (165414508224345609/125000000000000000), (361830591884797/500000000000000000), 4, 2638725203, (163357107028795579/1000000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (10767890250801769/1000000000000000000)⟩

theorem b011_12_check : b011_12.check r 247 = true := by decide +kernel

def b011_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (287793074047575944423/5000000000000000000000), (21/50), (500000000000000004601203163909/500000000000000000000000000000), (66599420566255366113375360771/50000000000000000000000000000), (193144581544628874879743/200000000000000000000000000000)⟩
theorem b011_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81737907665219063/250000000000000000):ℚ):ℝ)*ℓ + (((623395681696189209/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4087/12480):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (4087/12480) (371/1200) (3172/25) b011_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (4087/12480) (371/1200) (3172/25) b011_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81737907665219063/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (4087/12480) (371/1200) (3172/25) b011_12_w := by decide +kernel
  have ed : ((623395681696189209/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (4087/12480) (371/1200) (3172/25) b011_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_12 (4087/12480) (200076699567526591/200000000000000000) ⟨(81737907665219063/250000000000000000),(623395681696189209/500000000000000000),(131511079952220681/1000000000000000000),(742591565562529841/250000000000000000),(4625497376146087/500000000000000000)⟩ ⟨(4087/12480),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_12 (4087/12480) (200076699567526591/200000000000000000) ⟨(81737907665219063/250000000000000000),(623395681696189209/500000000000000000),(18296008072070863/125000000000000000),(742591565562529841/250000000000000000),(10296092145185963/1000000000000000000)⟩ ⟨(4087/12480),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(10374690855477387/1000000000000000000),(3022546516738725201/1000000000000000000),(755662590337323/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(218160387101996091/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(2187584621997149/200000000000000000),(3022546516738725201/1000000000000000000),(199171701242513/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(56000996495768539/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0100124469, Lean charge ≤ 0.0100124469. -/
def b011_13 : PairBlock :=
  ⟨.square (5099/15600) (163215445147276723/500000000000000000) (1255590204658299449/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(155208333333/500000000000), (311666666667/1000000000000), (125000000000000001/125000000000000000), (21/50), (169727/1000000), (82677788946002127/62500000000000000), (190737017999291/250000000000000000), 4, 2251723500, (10209819587236099/62500000000000000), 20, [((155208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (149/480), 700, (5006223466864501/500000000000000000)⟩

theorem b011_13_check : b011_13.check r 247 = true := by decide +kernel

def b011_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (516133257740377729467/10000000000000000000000), (21/50), (1000000000000000007852759567073/1000000000000000000000000000000), (6659940504566326055201065791/5000000000000000000000000000), (19831811224648266311403/20000000000000000000000000000)⟩
theorem b011_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163215445147276723/500000000000000000):ℚ):ℝ)*ℓ + (((1255590204658299449/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5099/15600):ℚ)*ℓ)) (Real.exp (((149/480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5099/15600) (149/480) (3172/25) b011_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5099/15600) (149/480) (3172/25) b011_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163215445147276723/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5099/15600) (149/480) (3172/25) b011_13_w := by decide +kernel
  have ed : ((1255590204658299449/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5099/15600) (149/480) (3172/25) b011_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_13 (5099/15600) (200076699567526591/200000000000000000) ⟨(163215445147276723/500000000000000000),(1255590204658299449/1000000000000000000),(131511079952220681/1000000000000000000),(2974361732206364581/1000000000000000000),(9275843401499173/1000000000000000000)⟩ ⟨(5099/15600),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_13 (5099/15600) (200076699567526591/200000000000000000) ⟨(163215445147276723/500000000000000000),(1255590204658299449/1000000000000000000),(18296008072070863/125000000000000000),(2974361732206364581/1000000000000000000),(5161873989955883/500000000000000000)⟩ ⟨(5099/15600),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(14247326407856029/1000000000000000000),(3022546516738725201/1000000000000000000),(259433551532231/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(255655417640007939/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(15020800421221603/1000000000000000000),(3022546516738725201/1000000000000000000),(547035912363963/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(2625033506323721/10000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00929183642, Lean charge ≤ 0.00929183642. -/
def b011_14 : PairBlock :=
  ⟨.square (20357/62400) (325898620702533069/1000000000000000000) (632185223908814103/500000000000000000) (200076699567526591/200000000000000000),
   ⟨(155833333333/500000000000), (312916666667/1000000000000), (1000000000000000007/1000000000000000000), (21/50), (168477/1000000), (66117379314834561/50000000000000000), (160873561721813/200000000000000000), 4, 1921480385, (32671424171409441/200000000000000000), 20, [((155833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (187/600), 700, (9291836417154491/1000000000000000000)⟩

theorem b011_14_check : b011_14.check r 247 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (456805960710923020337/10000000000000000000000), (21/50), (500000000000000003350527602321/500000000000000000000000000000), (2081230909666868559983438199/1562500000000000000000000000), (6363444377146672187267/6250000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325898620702533069/1000000000000000000):ℚ):ℝ)*ℓ + (((632185223908814103/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20357/62400):ℚ)*ℓ)) (Real.exp (((187/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20357/62400) (187/600) (3172/25) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20357/62400) (187/600) (3172/25) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325898620702533069/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20357/62400) (187/600) (3172/25) b011_14_w := by decide +kernel
  have ed : ((632185223908814103/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20357/62400) (187/600) (3172/25) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_14 (20357/62400) (200076699567526591/200000000000000000) ⟨(325898620702533069/1000000000000000000),(632185223908814103/500000000000000000),(131511079952220681/1000000000000000000),(1489235762715958041/500000000000000000),(9301438970327763/1000000000000000000)⟩ ⟨(20357/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_14 (20357/62400) (200076699567526591/200000000000000000) ⟨(325898620702533069/1000000000000000000),(632185223908814103/500000000000000000),(18296008072070863/125000000000000000),(1489235762715958041/500000000000000000),(10352235114779323/1000000000000000000)⟩ ⟨(20357/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(4891382128866611/250000000000000000),(3022546516738725201/1000000000000000000),(142509672483497/100000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(29959468552890583/100000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(20627722742737871/1000000000000000000),(3022546516738725201/1000000000000000000),(751231945976869/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(12304782665506463/40000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00859487301, Lean charge ≤ 0.00859487301. -/
def b011_15 : PairBlock :=
  ⟨.square (10159/31200) (40669361534416183/125000000000000000) (127313230556254833/100000000000000000) (200076699567526591/200000000000000000),
   ⟨(156458333333/500000000000), (314166666667/1000000000000), (500000000000000003/500000000000000000), (21/50), (167227/1000000), (330455891448157611/250000000000000000), (848036183947463/1000000000000000000), 4, 1639671510, (81678564800339341/500000000000000000), 20, [((156458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (751/2400), 700, (8594873011506831/1000000000000000000)⟩

theorem b011_15_check : b011_15.check r 247 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (397602818658734683237/10000000000000000000000), (21/50), (500000000000000002859131269213/500000000000000000000000000000), (332996863730746361016995988123/250000000000000000000000000000), (1045423084546327668003959/1000000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((40669361534416183/125000000000000000):ℚ):ℝ)*ℓ + (((127313230556254833/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10159/31200):ℚ)*ℓ)) (Real.exp (((751/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10159/31200) (751/2400) (3172/25) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10159/31200) (751/2400) (3172/25) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((40669361534416183/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10159/31200) (751/2400) (3172/25) b011_15_w := by decide +kernel
  have ed : ((127313230556254833/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10159/31200) (751/2400) (3172/25) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_15 (10159/31200) (200076699567526591/200000000000000000) ⟨(40669361534416183/125000000000000000),(127313230556254833/100000000000000000),(131511079952220681/1000000000000000000),(1491347952422027009/500000000000000000),(233194650912261/25000000000000000)⟩ ⟨(10159/31200),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_15 (10159/31200) (200076699567526591/200000000000000000) ⟨(40669361534416183/125000000000000000),(127313230556254833/100000000000000000),(18296008072070863/125000000000000000),(1491347952422027009/500000000000000000),(648847415290719/62500000000000000)⟩ ⟨(10159/31200),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(13434447107158567/500000000000000000),(3022546516738725201/1000000000000000000),(1957052839870487/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(351085756076376451/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(28327581328496217/1000000000000000000),(3022546516738725201/1000000000000000000),(2063299406495679/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(180244933160622477/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00792777539, Lean charge ≤ 0.00792777539. -/
def b011_16 : PairBlock :=
  ⟨.square (20279/62400) (40599971820675123/125000000000000000) (1281875988400299957/1000000000000000000) (200076699567526591/200000000000000000),
   ⟨(157083333333/500000000000), (315416666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (165977/1000000), (165158887088244291/125000000000000000), (447037637251903/500000000000000000), 4, 1399193393, (163357139847070501/1000000000000000000), 20, [((157083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (377/1200), 700, (7927775388885489/1000000000000000000)⟩

theorem b011_16_check : b011_16.check r 247 = true := by decide +kernel

def b011_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (6770448159045117199/200000000000000000000), (21/50), (500000000000000002439804289011/500000000000000000000000000000), (332996779723288615006209808107/250000000000000000000000000000), (1073425570461664596730631/1000000000000000000000000000000)⟩
theorem b011_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((40599971820675123/125000000000000000):ℚ):ℝ)*ℓ + (((1281875988400299957/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20279/62400):ℚ)*ℓ)) (Real.exp (((377/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20279/62400) (377/1200) (3172/25) b011_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20279/62400) (377/1200) (3172/25) b011_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((40599971820675123/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20279/62400) (377/1200) (3172/25) b011_16_w := by decide +kernel
  have ed : ((1281875988400299957/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20279/62400) (377/1200) (3172/25) b011_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_16 (20279/62400) (200076699567526591/200000000000000000) ⟨(40599971820675123/125000000000000000),(1281875988400299957/1000000000000000000),(131511079952220681/1000000000000000000),(597407032540772053/200000000000000000),(9354889452906429/1000000000000000000)⟩ ⟨(20279/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_16 (20279/62400) (200076699567526591/200000000000000000) ⟨(40599971820675123/125000000000000000),(1281875988400299957/1000000000000000000),(18296008072070863/125000000000000000),(597407032540772053/200000000000000000),(2082344794137677/200000000000000000)⟩ ⟨(20279/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(18449219905546561/500000000000000000),(3022546516738725201/1000000000000000000),(335947005499633/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(16457062033942959/40000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(19450810783392851/500000000000000000),(3022546516738725201/1000000000000000000),(2833482031511279/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(422446937107150323/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00729097189, Lean charge ≤ 0.00729097189. -/
def b011_17 : PairBlock :=
  ⟨.square (253/780) (162116668149959803/500000000000000000) (322650426172574929/250000000000000000) (200076699567526591/200000000000000000),
   ⟨(157708333333/500000000000), (316666666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (164727/1000000), (165086079323718021/125000000000000000), (471306892093993/500000000000000000), 4, 1193984368, (4083928796362519/25000000000000000), 20, [((157708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (757/2400), 700, (7290971886530307/1000000000000000000)⟩

theorem b011_17_check : b011_17.check r 247 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (139781659712355126927/5000000000000000000000), (21/50), (200000000000000000832790719723/200000000000000000000000000000), (66599338693124905897144990509/50000000000000000000000000000), (220435625031367618336497/200000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((162116668149959803/500000000000000000):ℚ):ℝ)*ℓ + (((322650426172574929/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((253/780):ℚ)*ℓ)) (Real.exp (((757/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (253/780) (757/2400) (3172/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (253/780) (757/2400) (3172/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((162116668149959803/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (253/780) (757/2400) (3172/25) b011_17_w := by decide +kernel
  have ed : ((322650426172574929/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (253/780) (757/2400) (3172/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_17 (253/780) (200076699567526591/200000000000000000) ⟨(162116668149959803/500000000000000000),(322650426172574929/250000000000000000),(131511079952220681/1000000000000000000),(23371012661084719/7812500000000000),(9382754349702219/1000000000000000000)⟩ ⟨(253/780),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_17 (253/780) (200076699567526591/200000000000000000) ⟨(162116668149959803/500000000000000000),(322650426172574929/250000000000000000),(18296008072070863/125000000000000000),(23371012661084719/7812500000000000),(2088547360514757/200000000000000000)⟩ ⟨(253/780),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(50671786104520337/1000000000000000000),(3022546516738725201/1000000000000000000),(1845393452111623/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(120534516007486667/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(53422709936872067/1000000000000000000),(3022546516738725201/1000000000000000000),(3891156270205663/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(495052514214586821/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00667773675, Lean charge ≤ 0.00667773675. -/
def b011_18 : PairBlock :=
  ⟨.square (20201/62400) (40456955674166011/125000000000000000) (129930966068071677/100000000000000000) (200076699567526591/200000000000000000),
   ⟨(158333333333/500000000000), (317916666667/1000000000000), (250000000000000001/250000000000000000), (21/50), (163477/1000000), (82504659446906493/62500000000000000), (248446851031169/250000000000000000), 4, 1018871786, (5104911435176177/31250000000000000), 20, [((158333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19/60), 700, (6677736745899363/1000000000000000000)⟩

theorem b011_18_check : b011_18.check r 247 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (220724158126027475063/10000000000000000000000), (21/50), (1000000000000000003553258277623/1000000000000000000000000000000), (332996604897480544152377970741/250000000000000000000000000000), (1131700839818615874009753/1000000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((40456955674166011/125000000000000000):ℚ):ℝ)*ℓ + (((129930966068071677/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20201/62400):ℚ)*ℓ)) (Real.exp (((19/60):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3172/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20201/62400) (19/60) (3172/25) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20201/62400) (19/60) (3172/25) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((40456955674166011/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20201/62400) (19/60) (3172/25) b011_18_w := by decide +kernel
  have ed : ((129930966068071677/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20201/62400) (19/60) (3172/25) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_18 (20201/62400) (200076699567526591/200000000000000000) ⟨(40456955674166011/125000000000000000),(129930966068071677/100000000000000000),(131511079952220681/1000000000000000000),(2996059629564784067/1000000000000000000),(941138613644057/100000000000000000)⟩ ⟨(20201/62400),0,(776728937530501283/1000000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_18 (20201/62400) (200076699567526591/200000000000000000) ⟨(40456955674166011/125000000000000000),(129930966068071677/100000000000000000),(18296008072070863/125000000000000000),(2996059629564784067/1000000000000000000),(5237301580498043/500000000000000000)⟩ ⟨(20201/62400),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(34897931470293813/500000000000000000),(3022546516738725201/1000000000000000000),(1016745912128411/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(565852389093536801/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(9204107601218191/125000000000000000),(3022546516738725201/1000000000000000000),(5363205430267207/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(581198052502318971/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(20487816178442477/250000000000000000),(3022546516738725201/1000000000000000000),(5969094003637899/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(306574584078336231/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(45604704980425703/500000000000000000),(3022546516738725201/1000000000000000000),(6643430628852633/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(323428391399951707/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(48111804233320117/500000000000000000),(3022546516738725201/1000000000000000000),(140173008021953/20000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(132879849818597699/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(10151346040189699/100000000000000000),(3022546516738725201/1000000000000000000),(462121748433251/62500000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(682417459216588871/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(112981573361680313/1000000000000000000),(3022546516738725201/1000000000000000000),(8229252280977493/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(719933068689303493/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(62872627278905237/500000000000000000),(3022546516738725201/1000000000000000000),(9158922044565227/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(6076088662648307/8000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(16582255803296693/125000000000000000),(3022546516738725201/1000000000000000000),(9662429887124531/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(97513585411927567/125000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(874692913042061/6250000000000000),(3022546516738725201/1000000000000000000),(5096808929550687/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(200316220365245729/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (200076699567526591/200000000000000000) ⟨(321328566688310353/1000000000000000000),(1222528561754607409/1000000000000000000),(18296008072070863/125000000000000000),(3022546516738725201/1000000000000000000),(2132205621571741/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(163885856079375847/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end ClosedCusp.Dyadic244.Exec
