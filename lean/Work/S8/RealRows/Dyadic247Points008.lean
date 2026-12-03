import S8.RealRows.Dyadic247Plan
import S8.RealRows.Funded247
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic247Prices001
import S8.RealRows.Dyadic247Prices002
import S8.RealRows.Dyadic247Prices003
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K8End11D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K8End11D2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K8End11D2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K8End11D2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K12End15D2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K12End15D2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K12End15D2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K12End15D2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K16End19D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K16End19D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K16End19D2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K16End19D2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K20End23D2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K20End23D2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K20End23D2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K20End23D2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K24End27D2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K24End27D2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K24End27D2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K24End27D2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K28End31D2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K28End31D2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K28End31D2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K28End31D2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K32End34D2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ8K32End34D2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
/-- plan block 8 (absolute), plan cells all; engine pair fee 0.0600382298, Lean charge ≤ 0.0600382298. -/
def b008_3 : PairBlock :=
  ⟨.square (666304889166666666666667820599/1924981760000000000000003328000) (332678529142621391/1000000000000000000) (224798652915061503/250000000000000000) (62521758182769413/62500000000000000),
   ⟨(10334971451/40000000000), (269267082129/1000000000000), (100000000000000387/100000000000000000), (21/50), (54237/250000), (166361245161225009/125000000000000000), (46251612924997/500000000000000000), 4, 1263366526141, (163357070060642673/1000000000000000000), 20, [((53567/200000), (35961863628247501/1000000000000000000)), ((57351/200000), (104218937011884867/1000000000000000000)), ((12227/40000), (84056595196523671/500000000000000000))]⟩,
   (248682894166666666666667094901/962490880000000000000001664000), 700, (3752389359447091/62500000000000000)⟩

theorem b008_3_check : b008_3.check r 250 = true := by decide +kernel

def b008_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (91381752911945062499/312500000000000000000), (21/50), (500000000000001934861765916679/500000000000000000000000000000), (33299890045090213103667685437/25000000000000000000000000000), (36651636595632110771521/100000000000000000000000000000)⟩
theorem b008_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332678529142621391/1000000000000000000):ℚ):ℝ)*ℓ + (((224798652915061503/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((666304889166666666666667820599/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((248682894166666666666667094901/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3211/25) b008_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3211/25) b008_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332678529142621391/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3211/25) b008_3_w := by decide +kernel
  have ed : ((224798652915061503/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3211/25) b008_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  LocalHeight.absolute pe context job8 s8_34 b008_3 (666304889166666666666667820599/1924981760000000000000003328000) (62521758182769413/62500000000000000) ⟨(332678529142621391/1000000000000000000),(224798652915061503/250000000000000000),(5449584387534959/100000000000000000),(736170136788883263/250000000000000000),(465240677281459/125000000000000000)⟩ ⟨(666304889166666666666667820599/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
    b008_3_check rfl (b008_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0446003174, Lean charge ≤ 0.0446003174. -/
def b009_4 : PairBlock :=
  ⟨.square (328450753166666666666667235687/962490880000000000000001664000) (332386694214939033/1000000000000000000) (15333547877440919/15625000000000000) (62521758182769413/62500000000000000),
   ⟨(16829192633/62500000000), (141441538473/500000000000), (250000000000000239/250000000000000000), (21/50), (102347/500000), (332531052700982853/250000000000000000), (156315766339049/1000000000000000000), 4, 261813265631, (163357070356636717/1000000000000000000), 20, [((275777/1000000), (5972202680442407/250000000000000000)), ((288797/1000000), (70020261756701287/1000000000000000000)), ((150909/500000), (57060214652980897/500000000000000000))]⟩,
   (259167110833333333333333779401/962490880000000000000001664000), 700, (22300158722915863/500000000000000000)⟩

theorem b009_4_check : b009_4.check r 250 = true := by decide +kernel

def b009_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1184569216098423890403/5000000000000000000000), (21/50), (1000000000000000955149282720697/1000000000000000000000000000000), (332998644676848912522745977327/250000000000000000000000000000), (451774383695825751340891/1000000000000000000000000000000)⟩
theorem b009_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332386694214939033/1000000000000000000):ℚ):ℝ)*ℓ + (((15333547877440919/15625000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((328450753166666666666667235687/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((259167110833333333333333779401/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3211/25) b009_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3211/25) b009_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332386694214939033/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3211/25) b009_4_w := by decide +kernel
  have ed : ((15333547877440919/15625000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3211/25) b009_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  LocalHeight.absolute pe context job9 s9_0 b009_4 (328450753166666666666667235687/962490880000000000000001664000) (62521758182769413/62500000000000000) ⟨(332386694214939033/1000000000000000000),(15333547877440919/15625000000000000),(2277372698244023/500000000000000000),(2941734381022756441/1000000000000000000),(12417653209049/40000000000000000)⟩ ⟨(328450753166666666666667235687/962490880000000000000001664000),0,(18068844446358907/125000000000000000),(1000000),(5)⟩
    b009_4_check rfl (b009_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K8End11D2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K8End11D2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K8End11D2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K8End11D2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K12End15D2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K12End15D2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K12End15D2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K12End15D2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K16End19D2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K16End19D2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K16End19D2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K16End19D2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K20End23D2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K20End23D2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K20End23D2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K20End23D2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K24End27D2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K24End27D2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K24End27D2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K24End27D2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K28End31D2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K28End31D2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K28End31D2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K28End31D2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K32End35D2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K32End35D2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K32End35D2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K32End35D2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K36End39D2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K36End39D2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K36End39D2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K36End39D2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K40End43D2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K40End43D2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K40End43D2.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ9K40End43D2.paid pe)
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
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0258627967, Lean charge ≤ 0.0258627967. -/
def b010_5 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (41108645561950847/125000000000000000) (218043510746653249/200000000000000000) (62521758182769413/62500000000000000),
   ⟨(56576615389/200000000000), (299222270727/1000000000000), (1000000000000000167/1000000000000000000), (21/50), (47429/250000), (166054765406614113/125000000000000000), (148411531128629/500000000000000000), 4, 38239048404, (163357072539632683/1000000000000000000), 20, [((142881/500000), (5062819972141347/500000000000000000)), ((291521/1000000), (3007838776254903/100000000000000000)), ((297279/1000000), (49637435188199881/1000000000000000000))]⟩,
   (136136190833333333333333567513/481245440000000000000000832000), 700, (2586279666683343/100000000000000000)⟩

theorem b010_5_check : b010_5.check r 250 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (408381411055018199193/2500000000000000000000), (21/50), (125000000000000020771622021857/125000000000000000000000000000), (5203094955494942925389062287/3906250000000000000000000000), (10014835019024870312571/15625000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41108645561950847/125000000000000000):ℚ):ℝ)*ℓ + (((218043510746653249/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((136136190833333333333333567513/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3211/25) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3211/25) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41108645561950847/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3211/25) b010_5_w := by decide +kernel
  have ed : ((218043510746653249/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3211/25) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(555018688800517/250000000000000000),(2965111431130785259/1000000000000000000),(153719903761727/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(100918808068012771/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K8End11D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K8End11D2.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K8End11D2.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K8End11D2.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  S8FlexTree.price_substep r job10 _ s10_12 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K12End15D2.paid pe)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  S8FlexTree.price_substep r job10 _ s10_13 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K12End15D2.paid pe)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  S8FlexTree.price_substep r job10 _ s10_14 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K12End15D2.paid pe)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  S8FlexTree.price_substep r job10 _ s10_15 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K12End15D2.paid pe)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  S8FlexTree.price_substep r job10 _ s10_16 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K16End19D2.paid pe)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  S8FlexTree.price_substep r job10 _ s10_17 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K16End19D2.paid pe)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  S8FlexTree.price_substep r job10 _ s10_18 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K16End19D2.paid pe)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  S8FlexTree.price_substep r job10 _ s10_19 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K16End19D2.paid pe)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  S8FlexTree.price_substep r job10 _ s10_20 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K20End23D2.paid pe)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  S8FlexTree.price_substep r job10 _ s10_21 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K20End23D2.paid pe)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  S8FlexTree.price_substep r job10 _ s10_22 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K20End23D2.paid pe)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  S8FlexTree.price_substep r job10 _ s10_23 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K20End23D2.paid pe)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  S8FlexTree.price_substep r job10 _ s10_24 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K24End27D2.paid pe)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  S8FlexTree.price_substep r job10 _ s10_25 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K24End27D2.paid pe)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  LocalHeight.absolute pe context job10 s10_26 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(16965369907685349/1000000000000000000),(2965111431130785259/1000000000000000000),(29367423589911/25000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(278978015076609717/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  S8FlexTree.price_substep r job10 _ s10_27 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K24End27D2.paid pe)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  S8FlexTree.price_substep r job10 _ s10_28 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K28End31D2.paid pe)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  LocalHeight.absolute pe context job10 s10_29 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(22170388241560393/1000000000000000000),(2965111431130785259/1000000000000000000),(383774233149931/250000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(159457505864244413/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(23389195902319353/1000000000000000000),(2965111431130785259/1000000000000000000),(1619488233332689/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(40945480504923839/125000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  S8FlexTree.price_substep r job10 _ s10_31 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K28End31D2.paid pe)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  S8FlexTree.price_substep r job10 _ s10_32 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K32End35D2.paid pe)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(30565060274779531/1000000000000000000),(2965111431130785259/1000000000000000000),(2116351313351533/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(74891225485968273/200000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(8061340364722251/250000000000000000),(2965111431130785259/1000000000000000000),(1116348413180201/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(192305604963884567/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  S8FlexTree.price_substep r job10 _ s10_35 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K32End35D2.paid pe)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  S8FlexTree.price_substep r job10 _ s10_36 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K36End39D2.paid pe)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(1685532791617281/40000000000000000),(2965111431130785259/1000000000000000000),(2917693851384069/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(109917522077268141/250000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(44454855992347213/1000000000000000000),(2965111431130785259/1000000000000000000),(1539046414737291/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(225796872111920111/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  S8FlexTree.price_substep r job10 _ s10_39 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K36End39D2.paid pe)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  S8FlexTree.price_substep r job10 _ s10_40 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K40End43D2.paid pe)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(29069423131995671/500000000000000000),(2965111431130785259/1000000000000000000),(125799506181847/31250000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(20657678266332403/40000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(7671860664234371/125000000000000000),(2965111431130785259/1000000000000000000),(4249650351515817/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(33163753422652659/62500000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  S8FlexTree.price_substep r job10 _ s10_43 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K40End43D2.paid pe)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  S8FlexTree.price_substep r job10 _ s10_44 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K44End47D2.paid pe)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(80465944951327533/1000000000000000000),(2965111431130785259/1000000000000000000),(5571531897757479/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(607567271487020371/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(42472361083978453/500000000000000000),(2965111431130785259/1000000000000000000),(1470411580300191/250000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(624247071160427581/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  S8FlexTree.price_substep r job10 _ s10_47 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K44End47D2.paid pe)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  S8FlexTree.price_substep r job10 _ s10_48 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K48End51D2.paid pe)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(111367333770437429/1000000000000000000),(2965111431130785259/1000000000000000000),(3855585445777823/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(357385747442682059/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(117566098694772851/1000000000000000000),(2965111431130785259/1000000000000000000),(8140378757361803/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(367197208581602523/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  S8FlexTree.price_substep r job10 _ s10_51 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K48End51D2.paid pe)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  S8FlexTree.price_substep r job10 _ s10_52 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ10K52End53D2.paid pe)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  LocalHeight.absolute pe context job10 s10_53 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (62521758182769413/62500000000000000) ⟨(41108645561950847/125000000000000000),(218043510746653249/200000000000000000),(148135062132903943/1000000000000000000),(2965111431130785259/1000000000000000000),(10257000329132951/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K0End3D2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic247PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0156485946, Lean charge ≤ 0.0156485946. -/
def b011_6 : PairBlock :=
  ⟨.square (20669/62400) (164914958136564497/500000000000000000) (149199690430726737/125000000000000000) (62521758182769413/62500000000000000),
   ⟨(150833333333/500000000000), (302916666667/1000000000000), (200000000000000003/200000000000000000), (21/50), (178477/1000000), (82889809451726673/62500000000000000), (120063516091109/250000000000000000), 4, 9027902354, (39882099807407/244140625000000), 20, [((150833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (181/600), 700, (3129718928846463/200000000000000000)⟩

theorem b011_6_check : b011_6.check r 250 = true := by decide +kernel

def b011_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (467511709023224023211/5000000000000000000000), (21/50), (200000000000000002977330503327/200000000000000000000000000000), (332997918908967441410555221791/250000000000000000000000000000), (693697010852863148259403/1000000000000000000000000000000)⟩
theorem b011_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((164914958136564497/500000000000000000):ℚ):ℝ)*ℓ + (((149199690430726737/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20669/62400):ℚ)*ℓ)) (Real.exp (((181/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20669/62400) (181/600) (3211/25) b011_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20669/62400) (181/600) (3211/25) b011_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((164914958136564497/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20669/62400) (181/600) (3211/25) b011_6_w := by decide +kernel
  have ed : ((149199690430726737/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20669/62400) (181/600) (3211/25) b011_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  LocalHeight.absolute pe context job11 s11_8 b011_6 (20669/62400) (62521758182769413/62500000000000000) ⟨(164914958136564497/500000000000000000),(149199690430726737/125000000000000000),(112989072021339947/1000000000000000000),(2949753001640282791/1000000000000000000),(774220795003317/100000000000000000)⟩ ⟨(20669/62400),0,(179989239875801023/250000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  LocalHeight.absolute pe context job11 s11_9 b011_6 (20669/62400) (62521758182769413/62500000000000000) ⟨(164914958136564497/500000000000000000),(149199690430726737/125000000000000000),(59639051878863501/500000000000000000),(2949753001640282791/1000000000000000000),(32692573419969/4000000000000000)⟩ ⟨(20669/62400),0,(369861120260362019/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  LocalHeight.absolute pe context job11 s11_10 b011_6 (20669/62400) (62521758182769413/62500000000000000) ⟨(164914958136564497/500000000000000000),(149199690430726737/125000000000000000),(415393136820573/3125000000000000),(2949753001640282791/1000000000000000000),(4554153761948303/500000000000000000)⟩ ⟨(20669/62400),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  LocalHeight.absolute pe context job11 s11_11 b011_6 (20669/62400) (62521758182769413/62500000000000000) ⟨(164914958136564497/500000000000000000),(149199690430726737/125000000000000000),(148135062132903943/1000000000000000000),(2949753001640282791/1000000000000000000),(1268809048528401/125000000000000000)⟩ ⟨(20669/62400),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0147170195, Lean charge ≤ 0.0147170195. -/
def b011_7 : PairBlock :=
  ⟨.square (2063/6240) (329379877477518901/1000000000000000000) (150314072669508797/125000000000000000) (62521758182769413/62500000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (1000000000000000013/1000000000000000000), (21/50), (177227/1000000), (331480032518341551/250000000000000000), (506655827219483/1000000000000000000), 4, 7688840893, (32671416539376611/200000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (7358509727946231/500000000000000000)⟩

theorem b011_7_check : b011_7.check r 250 = true := by decide +kernel

def b011_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (40000000000000000507143733449/40000000000000000000000000000), (20812366404419408226333246513/15625000000000000000000000000), (44531860197257888917829/62500000000000000000000000000)⟩
theorem b011_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379877477518901/1000000000000000000):ℚ):ℝ)*ℓ + (((150314072669508797/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (3211/25) b011_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (3211/25) b011_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379877477518901/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (3211/25) b011_7_w := by decide +kernel
  have ed : ((150314072669508797/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (3211/25) b011_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  LocalHeight.absolute pe context job11 s11_12 b011_7 (2063/6240) (62521758182769413/62500000000000000) ⟨(329379877477518901/1000000000000000000),(150314072669508797/125000000000000000),(112989072021339947/1000000000000000000),(1476537926380558763/500000000000000000),(7759616820839783/1000000000000000000)⟩ ⟨(2063/6240),0,(179989239875801023/250000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  LocalHeight.absolute pe context job11 s11_13 b011_7 (2063/6240) (62521758182769413/62500000000000000) ⟨(329379877477518901/1000000000000000000),(150314072669508797/125000000000000000),(59639051878863501/500000000000000000),(1476537926380558763/500000000000000000),(8191521212790603/1000000000000000000)⟩ ⟨(2063/6240),0,(369861120260362019/500000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  LocalHeight.absolute pe context job11 s11_14 b011_7 (2063/6240) (62521758182769413/62500000000000000) ⟨(329379877477518901/1000000000000000000),(150314072669508797/125000000000000000),(415393136820573/3125000000000000),(1476537926380558763/500000000000000000),(71318657505337/7812500000000000)⟩ ⟨(2063/6240),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  LocalHeight.absolute pe context job11 s11_15 b011_7 (2063/6240) (62521758182769413/62500000000000000) ⟨(329379877477518901/1000000000000000000),(150314072669508797/125000000000000000),(148135062132903943/1000000000000000000),(1476537926380558763/500000000000000000),(10173296402200119/1000000000000000000)⟩ ⟨(2063/6240),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_7_check rfl (b011_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0138165106, Lean charge ≤ 0.0138165106. -/
def b011_8 : PairBlock :=
  ⟨.square (20591/62400) (20557366798539693/62500000000000000) (75712982374333141/62500000000000000) (62521758182769413/62500000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (1000000000000000011/1000000000000000000), (21/50), (175977/1000000), (165698236476368481/125000000000000000), (267254507877173/500000000000000000), 4, 6548395403, (163357084911041583/1000000000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (13816510584253669/1000000000000000000)⟩

theorem b011_8_check : b011_8.check r 250 = true := by decide +kernel

def b011_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (200000000000000002159608801317/200000000000000000000000000000), (332997804501873366964907999481/250000000000000000000000000000), (731832708877678364000173/1000000000000000000000000000000)⟩
theorem b011_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((20557366798539693/62500000000000000):ℚ):ℝ)*ℓ + (((75712982374333141/62500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (3211/25) b011_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (3211/25) b011_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((20557366798539693/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (3211/25) b011_8_w := by decide +kernel
  have ed : ((75712982374333141/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (3211/25) b011_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  LocalHeight.absolute pe context job11 s11_16 b011_8 (20591/62400) (62521758182769413/62500000000000000) ⟨(20557366798539693/62500000000000000),(75712982374333141/62500000000000000),(112989072021339947/1000000000000000000),(1478256081395518309/500000000000000000),(7777641880375327/1000000000000000000)⟩ ⟨(20591/62400),0,(179989239875801023/250000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_8 (20591/62400) (62521758182769413/62500000000000000) ⟨(20557366798539693/62500000000000000),(75712982374333141/62500000000000000),(59639051878863501/500000000000000000),(1478256081395518309/500000000000000000),(8210549556709683/1000000000000000000)⟩ ⟨(20591/62400),0,(369861120260362019/500000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  LocalHeight.absolute pe context job11 s11_18 b011_8 (20591/62400) (62521758182769413/62500000000000000) ⟨(20557366798539693/62500000000000000),(75712982374333141/62500000000000000),(415393136820573/3125000000000000),(1478256081395518309/500000000000000000),(571874606978979/62500000000000000)⟩ ⟨(20591/62400),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  LocalHeight.absolute pe context job11 s11_19 b011_8 (20591/62400) (62521758182769413/62500000000000000) ⟨(20557366798539693/62500000000000000),(75712982374333141/62500000000000000),(148135062132903943/1000000000000000000),(1478256081395518309/500000000000000000),(318654008576177/31250000000000000)⟩ ⟨(20591/62400),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_8_check rfl (b011_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0129485732, Lean charge ≤ 0.0129485732. -/
def b011_9 : PairBlock :=
  ⟨.square (2569/7800) (328443965872979267/1000000000000000000) (122028315999628539/100000000000000000) (62521758182769413/62500000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (100000000000000001/100000000000000000), (21/50), (174727/1000000), (165654159867782649/125000000000000000), (281946710739117/500000000000000000), 4, 5577106218, (163357087510810177/1000000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (2589714643436973/200000000000000000)⟩

theorem b011_9_check : b011_9.check r 250 = true := by decide +kernel

def b011_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (250000000000000002299106676823/250000000000000000000000000000), (332997744960947296308880902267/250000000000000000000000000000), (751679684234563706365911/1000000000000000000000000000000)⟩
theorem b011_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328443965872979267/1000000000000000000):ℚ):ℝ)*ℓ + (((122028315999628539/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (3211/25) b011_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (3211/25) b011_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328443965872979267/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (3211/25) b011_9_w := by decide +kernel
  have ed : ((122028315999628539/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (3211/25) b011_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_9 (2569/7800) (62521758182769413/62500000000000000) ⟨(328443965872979267/1000000000000000000),(122028315999628539/100000000000000000),(112989072021339947/1000000000000000000),(2960062019640414919/1000000000000000000),(3898142828018213/500000000000000000)⟩ ⟨(2569/7800),0,(179989239875801023/250000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0090708293, Lean charge ≤ 0.0090708293. -/
def b011_10 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (64265714606673227/200000000000000000) (3056328017531601/2500000000000000) (62521758182769413/62500000000000000),
   ⟨(149611135363/500000000000), (321007862433/1000000000000), (1000000000000000021/1000000000000000000), (21/50), (85327/500000), (330986043931532811/250000000000000000), (671318689489063/1000000000000000000), 4, 3305322087, (163357099557682769/1000000000000000000), 20, [((149611135363/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (907082930407627/100000000000000000)⟩

theorem b011_10_check : b011_10.check r 250 = true := by decide +kernel

def b011_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (147899434046596643883/2000000000000000000000), (21/50), (500000000000000010188667174551/500000000000000000000000000000), (33299693464162213491275326587/25000000000000000000000000000), (102178612595502908224471/100000000000000000000000000000)⟩
theorem b011_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((64265714606673227/200000000000000000):ℚ):ℝ)*ℓ + (((3056328017531601/2500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3211/25) b011_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3211/25) b011_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((64265714606673227/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3211/25) b011_10_w := by decide +kernel
  have ed : ((3056328017531601/2500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3211/25) b011_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(2968602800215693/1000000000000000000),(3023590117451461241/1000000000000000000),(42743567117401/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(93358603491991/800000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  LocalHeight.absolute pe context job11 s11_22 b011_9 (2569/7800) (62521758182769413/62500000000000000) ⟨(328443965872979267/1000000000000000000),(122028315999628539/100000000000000000),(415393136820573/3125000000000000),(2960062019640414919/1000000000000000000),(4585963575094849/500000000000000000)⟩ ⟨(2569/7800),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  LocalHeight.absolute pe context job11 s11_23 b011_9 (2569/7800) (62521758182769413/62500000000000000) ⟨(328443965872979267/1000000000000000000),(122028315999628539/100000000000000000),(148135062132903943/1000000000000000000),(2960062019640414919/1000000000000000000),(10221371318499723/1000000000000000000)⟩ ⟨(2569/7800),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_9_check rfl (b011_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(775875527311089/200000000000000000),(3023590117451461241/1000000000000000000),(279287007291451/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(13340415067934477/100000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(4092644771568773/1000000000000000000),(3023590117451461241/1000000000000000000),(58928138337847/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(137022011508631259/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0121056739, Lean charge ≤ 0.0121056739. -/
def b011_11 : PairBlock :=
  ⟨.square (20513/62400) (163979121774263439/500000000000000000) (614569565801700241/500000000000000000) (62521758182769413/62500000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (125000000000000001/125000000000000000), (21/50), (173477/1000000), (82803830083196529/62500000000000000), (148723305601157/250000000000000000), 4, 4749883270, (163357090563345333/1000000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (12105673866985601/1000000000000000000)⟩

theorem b011_11_check : b011_11.check r 250 = true := by decide +kernel

def b011_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (500000000000000003916184455769/500000000000000000000000000000), (2081235523783112328058282179/1562500000000000000000000000), (4825405629223980572607/6250000000000000000000000000)⟩
theorem b011_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163979121774263439/500000000000000000):ℚ):ℝ)*ℓ + (((614569565801700241/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (3211/25) b011_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (3211/25) b011_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163979121774263439/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (3211/25) b011_11_w := by decide +kernel
  have ed : ((614569565801700241/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (3211/25) b011_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  LocalHeight.absolute pe context job11 s11_26 b011_11 (20513/62400) (62521758182769413/62500000000000000) ⟨(163979121774263439/500000000000000000),(614569565801700241/500000000000000000),(415393136820573/3125000000000000),(148186277050011007/50000000000000000),(287330991176943/31250000000000000)⟩ ⟨(20513/62400),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  LocalHeight.absolute pe context job11 s11_27 b011_11 (20513/62400) (62521758182769413/62500000000000000) ⟨(163979121774263439/500000000000000000),(614569565801700241/500000000000000000),(148135062132903943/1000000000000000000),(148186277050011007/50000000000000000),(2049325829333119/200000000000000000)⟩ ⟨(20513/62400),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_11_check rfl (b011_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(5348278523497949/1000000000000000000),(3023590117451461241/1000000000000000000),(385037200017259/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(39159336977984023/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(5642297859798627/1000000000000000000),(3023590117451461241/1000000000000000000),(203102228133339/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(160885282646560923/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0113003509, Lean charge ≤ 0.0113003509. -/
def b011_12 : PairBlock :=
  ⟨.square (10237/31200) (163730387839571973/500000000000000000) (1237975854654782943/1000000000000000000) (62521758182769413/62500000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (1000000000000000007/1000000000000000000), (21/50), (172227/1000000), (165558604163703771/125000000000000000), (313798612098743/500000000000000000), 4, 4045357968, (163357094147499289/1000000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (1412543863104841/125000000000000000)⟩

theorem b011_12_check : b011_12.check r 250 = true := by decide +kernel

def b011_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (250000000000000001667658665669/250000000000000000000000000000), (332997620991134823938493520089/250000000000000000000000000000), (793002955058687168826637/1000000000000000000000000000000)⟩
theorem b011_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163730387839571973/500000000000000000):ℚ):ℝ)*ℓ + (((1237975854654782943/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (3211/25) b011_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (3211/25) b011_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163730387839571973/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (3211/25) b011_12_w := by decide +kernel
  have ed : ((1237975854654782943/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (3211/25) b011_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  LocalHeight.absolute pe context job11 s11_30 b011_12 (10237/31200) (62521758182769413/62500000000000000) ⟨(163730387839571973/500000000000000000),(1237975854654782943/1000000000000000000),(415393136820573/3125000000000000),(593500574844980771/200000000000000000),(9217990924173997/1000000000000000000)⟩ ⟨(10237/31200),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  LocalHeight.absolute pe context job11 s11_31 b011_12 (10237/31200) (62521758182769413/62500000000000000) ⟨(163730387839571973/500000000000000000),(1237975854654782943/1000000000000000000),(148135062132903943/1000000000000000000),(593500574844980771/200000000000000000),(160511026103907/15625000000000000)⟩ ⟨(10237/31200),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_12_check rfl (b011_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(3686684546429899/500000000000000000),(3023590117451461241/1000000000000000000),(530829009322371/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(91958378491006551/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(7778716921597161/1000000000000000000),(3023590117451461241/1000000000000000000),(560011108258391/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(47226124268788219/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.010518774, Lean charge ≤ 0.010518774. -/
def b011_13 : PairBlock :=
  ⟨.square (4087/12480) (32695163524877133/100000000000000000) (249358709730695771/200000000000000000) (62521758182769413/62500000000000000),
   ⟨(154583333333/500000000000), (310416666667/1000000000000), (500000000000000003/500000000000000000), (21/50), (170977/1000000), (82753425664069233/62500000000000000), (165524778643589/250000000000000000), 4, 3445331213, (40839274588964229/250000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (5259386994545833/500000000000000000)⟩

theorem b011_13_check : b011_13.check r 250 = true := by decide +kernel

def b011_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (287793074047575944423/5000000000000000000000), (21/50), (500000000000000002840607184459/500000000000000000000000000000), (332997556473479698396731967911/250000000000000000000000000000), (814508840100534422677363/1000000000000000000000000000000)⟩
theorem b011_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((32695163524877133/100000000000000000):ℚ):ℝ)*ℓ + (((249358709730695771/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4087/12480):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (4087/12480) (371/1200) (3211/25) b011_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (4087/12480) (371/1200) (3211/25) b011_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((32695163524877133/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (4087/12480) (371/1200) (3211/25) b011_13_w := by decide +kernel
  have ed : ((249358709730695771/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (4087/12480) (371/1200) (3211/25) b011_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  LocalHeight.absolute pe context job11 s11_34 b011_13 (4087/12480) (62521758182769413/62500000000000000) ⟨(32695163524877133/100000000000000000),(249358709730695771/200000000000000000),(415393136820573/3125000000000000),(371424274529436089/125000000000000000),(9242128549378873/1000000000000000000)⟩ ⟨(4087/12480),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  LocalHeight.absolute pe context job11 s11_35 b011_13 (4087/12480) (62521758182769413/62500000000000000) ⟨(32695163524877133/100000000000000000),(249358709730695771/200000000000000000),(148135062132903943/1000000000000000000),(371424274529436089/125000000000000000),(160931329727681/15625000000000000)⟩ ⟨(4087/12480),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_13_check rfl (b011_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(10165246918364043/1000000000000000000),(3023590117451461241/1000000000000000000),(182955982646313/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(215947051898491067/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(10724077042700039/1000000000000000000),(3023590117451461241/1000000000000000000),(772055639800519/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(221803439246897703/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00976882408, Lean charge ≤ 0.00976882408. -/
def b011_14 : PairBlock :=
  ⟨.square (5099/15600) (6528617887265413/20000000000000000) (1255592430801708609/1000000000000000000) (62521758182769413/62500000000000000),
   ⟨(155208333333/500000000000), (311666666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (169727/1000000), (330904506804914409/250000000000000000), (698497731695197/1000000000000000000), 4, 2934303283, (81678551648563669/500000000000000000), 20, [((155208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (149/480), 700, (9768824081049879/1000000000000000000)⟩

theorem b011_14_check : b011_14.check r 250 = true := by decide +kernel

def b011_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (516133257740377729467/10000000000000000000000), (21/50), (250000000000000001209637401003/250000000000000000000000000000), (16649874510306732812768303733/12500000000000000000000000000), (41829897755729077232089/50000000000000000000000000000)⟩
theorem b011_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((6528617887265413/20000000000000000):ℚ):ℝ)*ℓ + (((1255592430801708609/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5099/15600):ℚ)*ℓ)) (Real.exp (((149/480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5099/15600) (149/480) (3211/25) b011_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5099/15600) (149/480) (3211/25) b011_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((6528617887265413/20000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5099/15600) (149/480) (3211/25) b011_14_w := by decide +kernel
  have ed : ((1255592430801708609/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5099/15600) (149/480) (3211/25) b011_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  LocalHeight.absolute pe context job11 s11_38 b011_14 (5099/15600) (62521758182769413/62500000000000000) ⟨(6528617887265413/20000000000000000),(1255592430801708609/1000000000000000000),(415393136820573/3125000000000000),(743849928360905041/250000000000000000),(9267008643592183/1000000000000000000)⟩ ⟨(5099/15600),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  LocalHeight.absolute pe context job11 s11_39 b011_14 (5099/15600) (62521758182769413/62500000000000000) ⟨(6528617887265413/20000000000000000),(1255592430801708609/1000000000000000000),(148135062132903943/1000000000000000000),(743849928360905041/250000000000000000),(10327331956179251/1000000000000000000)⟩ ⟨(5099/15600),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_14_check rfl (b011_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(14014250963155263/1000000000000000000),(3023590117451461241/1000000000000000000),(63057766245307/62500000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(253555630214870927/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(7392339223610191/500000000000000000),(3023590117451461241/1000000000000000000),(133048680230991/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(52086389073289273/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00904867418, Lean charge ≤ 0.00904867418. -/
def b011_15 : PairBlock :=
  ⟨.square (20357/62400) (325898624264074923/1000000000000000000) (126437271604067689/100000000000000000) (62521758182769413/62500000000000000),
   ⟨(155833333333/500000000000), (312916666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (168477/1000000), (330789307958082723/250000000000000000), (736897347305759/1000000000000000000), 4, 2499073449, (163357109098952081/1000000000000000000), 20, [((155833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (187/600), 700, (4524337087599943/500000000000000000)⟩

theorem b011_15_check : b011_15.check r 250 = true := by decide +kernel

def b011_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (456805960710923020337/10000000000000000000000), (21/50), (500000000000000002060436444589/500000000000000000000000000000), (332997422141648890472172495441/250000000000000000000000000000), (859286117036509275834853/1000000000000000000000000000000)⟩
theorem b011_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325898624264074923/1000000000000000000):ℚ):ℝ)*ℓ + (((126437271604067689/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20357/62400):ℚ)*ℓ)) (Real.exp (((187/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20357/62400) (187/600) (3211/25) b011_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20357/62400) (187/600) (3211/25) b011_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325898624264074923/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20357/62400) (187/600) (3211/25) b011_15_w := by decide +kernel
  have ed : ((126437271604067689/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20357/62400) (187/600) (3211/25) b011_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  LocalHeight.absolute pe context job11 s11_42 b011_15 (20357/62400) (62521758182769413/62500000000000000) ⟨(325898624264074923/1000000000000000000),(126437271604067689/100000000000000000),(415393136820573/3125000000000000),(2979519661695114089/1000000000000000000),(46463177645579/5000000000000000)⟩ ⟨(20357/62400),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  LocalHeight.absolute pe context job11 s11_43 b011_15 (20357/62400) (62521758182769413/62500000000000000) ⟨(325898624264074923/1000000000000000000),(126437271604067689/100000000000000000),(148135062132903943/1000000000000000000),(2979519661695114089/1000000000000000000),(10355891048329057/1000000000000000000)⟩ ⟨(20357/62400),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_15_check rfl (b011_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(9660327566834253/500000000000000000),(3023590117451461241/1000000000000000000),(695473405366081/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(297713986129715703/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(10191399964647611/500000000000000000),(3023590117451461241/1000000000000000000),(733706759923459/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(305787856120000849/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00835219658, Lean charge ≤ 0.00835219658. -/
def b011_16 : PairBlock :=
  ⟨.square (10159/31200) (325354895341415473/1000000000000000000) (636567308544456433/500000000000000000) (62521758182769413/62500000000000000),
   ⟨(156458333333/500000000000), (314166666667/1000000000000), (250000000000000001/250000000000000000), (21/50), (167227/1000000), (330667776103660041/250000000000000000), (777407965446653/1000000000000000000), 4, 2128398976, (163357115911202287/1000000000000000000), 20, [((156458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (751/2400), 700, (8352196578111331/1000000000000000000)⟩

theorem b011_16_check : b011_16.check r 250 = true := by decide +kernel

def b011_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (397602818658734683237/10000000000000000000000), (21/50), (1000000000000000003509645401731/1000000000000000000000000000000), (332997352231284749364320598693/250000000000000000000000000000), (882589571750211893133769/1000000000000000000000000000000)⟩
theorem b011_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((325354895341415473/1000000000000000000):ℚ):ℝ)*ℓ + (((636567308544456433/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10159/31200):ℚ)*ℓ)) (Real.exp (((751/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10159/31200) (751/2400) (3211/25) b011_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10159/31200) (751/2400) (3211/25) b011_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((325354895341415473/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10159/31200) (751/2400) (3211/25) b011_16_w := by decide +kernel
  have ed : ((636567308544456433/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10159/31200) (751/2400) (3211/25) b011_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  LocalHeight.absolute pe context job11 s11_46 b011_16 (10159/31200) (62521758182769413/62500000000000000) ⟨(325354895341415473/1000000000000000000),(636567308544456433/500000000000000000),(415393136820573/3125000000000000),(1491877153117475991/500000000000000000),(4659506900900173/500000000000000000)⟩ ⟨(10159/31200),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  LocalHeight.absolute pe context job11 s11_47 b011_16 (10159/31200) (62521758182769413/62500000000000000) ⟨(325354895341415473/1000000000000000000),(636567308544456433/500000000000000000),(148135062132903943/1000000000000000000),(1491877153117475991/500000000000000000),(649080468795311/62500000000000000)⟩ ⟨(10159/31200),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_16_check rfl (b011_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(13318147212275507/500000000000000000),(3023590117451461241/1000000000000000000),(383523938740449/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(87390701462765459/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(14050306688806827/500000000000000000),(3023590117451461241/1000000000000000000),(505760005118777/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(179521396307385437/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.0076906327, Lean charge ≤ 0.0076906327. -/
def b011_17 : PairBlock :=
  ⟨.square (20279/62400) (324799777147475063/1000000000000000000) (640939172240357253/500000000000000000) (62521758182769413/62500000000000000),
   ⟨(157083333333/500000000000), (315416666667/1000000000000), (1000000000000000003/1000000000000000000), (21/50), (165977/1000000), (41317445385906069/31250000000000000), (102518204697977/125000000000000000), 4, 1812704706, (163357123909850119/1000000000000000000), 20, [((157083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (377/1200), 700, (1538126540031789/200000000000000000)⟩

theorem b011_17_check : b011_17.check r 250 = true := by decide +kernel

def b011_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (6770448159045117199/200000000000000000000), (21/50), (1000000000000000002989078085431/1000000000000000000000000000000), (3329972804249828379601661229/2500000000000000000000000000), (9065250057206799446257/10000000000000000000000000000)⟩
theorem b011_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324799777147475063/1000000000000000000):ℚ):ℝ)*ℓ + (((640939172240357253/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20279/62400):ℚ)*ℓ)) (Real.exp (((377/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20279/62400) (377/1200) (3211/25) b011_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20279/62400) (377/1200) (3211/25) b011_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324799777147475063/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20279/62400) (377/1200) (3211/25) b011_17_w := by decide +kernel
  have ed : ((640939172240357253/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20279/62400) (377/1200) (3211/25) b011_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  LocalHeight.absolute pe context job11 s11_50 b011_17 (20279/62400) (62521758182769413/62500000000000000) ⟨(324799777147475063/1000000000000000000),(640939172240357253/500000000000000000),(415393136820573/3125000000000000),(747025985422601301/250000000000000000),(9346148332825667/1000000000000000000)⟩ ⟨(20279/62400),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  LocalHeight.absolute pe context job11 s11_51 b011_17 (20279/62400) (62521758182769413/62500000000000000) ⟨(324799777147475063/1000000000000000000),(640939172240357253/500000000000000000),(148135062132903943/1000000000000000000),(747025985422601301/250000000000000000),(5207763370951571/500000000000000000)⟩ ⟨(20279/62400),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_17_check rfl (b011_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(18360976265111067/500000000000000000),(3023590117451461241/1000000000000000000),(2643713807962983/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(82088286696229617/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(38740726246505577/1000000000000000000),(3023590117451461241/1000000000000000000),(557810169947307/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(52696552670662761/125000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.00705437078, Lean charge ≤ 0.00705437078. -/
def b011_18 : PairBlock :=
  ⟨.square (253/780) (324233338409157297/1000000000000000000) (1290604106603284059/1000000000000000000) (62521758182769413/62500000000000000),
   ⟨(157708333333/500000000000), (316666666667/1000000000000), (1000000000000000003/1000000000000000000), (21/50), (164727/1000000), (330404301614810553/250000000000000000), (865232795063149/1000000000000000000), 4, 1543835713, (163357133301514471/1000000000000000000), 20, [((157708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (757/2400), 700, (7054370784450869/1000000000000000000)⟩

theorem b011_18_check : b011_18.check r 250 = true := by decide +kernel

def b011_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (139781659712355126927/5000000000000000000000), (21/50), (500000000000000001272861896019/500000000000000000000000000000), (83249301667831543228141269273/62500000000000000000000000000), (232777389485590619576909/250000000000000000000000000000)⟩
theorem b011_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((324233338409157297/1000000000000000000):ℚ):ℝ)*ℓ + (((1290604106603284059/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((253/780):ℚ)*ℓ)) (Real.exp (((757/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3211/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (253/780) (757/2400) (3211/25) b011_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (253/780) (757/2400) (3211/25) b011_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((324233338409157297/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (253/780) (757/2400) (3211/25) b011_18_w := by decide +kernel
  have ed : ((1290604106603284059/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (253/780) (757/2400) (3211/25) b011_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_18 (253/780) (62521758182769413/62500000000000000) ⟨(324233338409157297/1000000000000000000),(1290604106603284059/1000000000000000000),(415393136820573/3125000000000000),(1496284446037518573/500000000000000000),(9374044270718317/1000000000000000000)⟩ ⟨(253/780),0,(390447786579152279/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_18 (253/780) (62521758182769413/62500000000000000) ⟨(324233338409157297/1000000000000000000),(1290604106603284059/1000000000000000000),(148135062132903943/1000000000000000000),(1496284446037518573/500000000000000000),(417864580379207/40000000000000000)⟩ ⟨(253/780),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
    b011_18_check rfl (b011_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(2531323944949633/50000000000000000),(3023590117451461241/1000000000000000000),(728947738841837/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(481922468575894071/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(26704824018224687/500000000000000000),(3023590117451461241/1000000000000000000),(3845106653198707/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(247495995061637603/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(2975309102126591/50000000000000000),(3023590117451461241/1000000000000000000),(4284012812105463/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(65309952751203947/125000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(16578707300089551/250000000000000000),(3023590117451461241/1000000000000000000),(4774185944644629/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(17236284848854823/31250000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(3500297390061911/50000000000000000),(3023590117451461241/1000000000000000000),(2519959834507059/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(56670335428701387/100000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(9237814502889533/125000000000000000),(3023590117451461241/1000000000000000000),(1064088854712847/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(145565324916459101/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(1286849680815211/15625000000000000),(3023590117451461241/1000000000000000000),(296460250986407/50000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(614670272736938473/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(91781755896274961/1000000000000000000),(3023590117451461241/1000000000000000000),(660761965699873/100000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(324441573227806359/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(48445188578921249/500000000000000000),(3023590117451461241/1000000000000000000),(217981352349897/31250000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(13333944164203799/20000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(51141673495538217/500000000000000000),(3023590117451461241/1000000000000000000),(3681828962422849/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(342500163444811147/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(7124157580075201/62500000000000000),(3023590117451461241/1000000000000000000),(8206201453606651/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(144625561752353843/200000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(63514381451184537/500000000000000000),(3023590117451461241/1000000000000000000),(9145148102271063/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(381688743258700463/500000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(67049625643543697/500000000000000000),(3023590117451461241/1000000000000000000),(1206771487618343/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(784334809513314439/1000000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(141563286809132863/1000000000000000000),(3023590117451461241/1000000000000000000),(10191528234505471/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(201466870676524859/250000000000000000),(1000000),(5)⟩
    b011_10_check rfl (b011_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_10 (25841947833333333333333378151/80207573333333333333333472000) (62521758182769413/62500000000000000) ⟨(64265714606673227/200000000000000000),(3056328017531601/2500000000000000),(148135062132903943/1000000000000000000),(3023590117451461241/1000000000000000000),(2666162078949261/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(412180317675032041/500000000000000000),(1000000),(5)⟩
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
end ClosedCusp.Dyadic247.Exec
