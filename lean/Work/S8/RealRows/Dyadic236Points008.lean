import S8.RealRows.Dyadic236Plan
import S8.RealRows.Funded236
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic236Prices005
import S8.RealRows.Dyadic236Prices006
import S8.RealRows.Dyadic236Prices007
import S8.RealRows.Dyadic236Prices008
import S8.RealRows.Dyadic236Prices009
import S8.RealRows.Dyadic236Prices010
import S8.RealRows.Dyadic236Prices011
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K8End11D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K8End11D2.paid pe)
def s8_10 := job8.block.steps[10]'(by decide +kernel)
theorem s8_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_10 :=
  S8FlexTree.price_substep r job8 _ s8_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K8End11D2.paid pe)
def s8_11 := job8.block.steps[11]'(by decide +kernel)
theorem s8_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_11 :=
  S8FlexTree.price_substep r job8 _ s8_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K8End11D2.paid pe)
def s8_12 := job8.block.steps[12]'(by decide +kernel)
theorem s8_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_12 :=
  S8FlexTree.price_substep r job8 _ s8_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K12End15D2.paid pe)
def s8_13 := job8.block.steps[13]'(by decide +kernel)
theorem s8_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_13 :=
  S8FlexTree.price_substep r job8 _ s8_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K12End15D2.paid pe)
def s8_14 := job8.block.steps[14]'(by decide +kernel)
theorem s8_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_14 :=
  S8FlexTree.price_substep r job8 _ s8_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K12End15D2.paid pe)
def s8_15 := job8.block.steps[15]'(by decide +kernel)
theorem s8_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_15 :=
  S8FlexTree.price_substep r job8 _ s8_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K12End15D2.paid pe)
def s8_16 := job8.block.steps[16]'(by decide +kernel)
theorem s8_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_16 :=
  S8FlexTree.price_substep r job8 _ s8_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K16End19D2.paid pe)
def s8_17 := job8.block.steps[17]'(by decide +kernel)
theorem s8_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_17 :=
  S8FlexTree.price_substep r job8 _ s8_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K16End19D2.paid pe)
def s8_18 := job8.block.steps[18]'(by decide +kernel)
theorem s8_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_18 :=
  S8FlexTree.price_substep r job8 _ s8_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K16End19D2.paid pe)
def s8_19 := job8.block.steps[19]'(by decide +kernel)
theorem s8_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_19 :=
  S8FlexTree.price_substep r job8 _ s8_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K16End19D2.paid pe)
def s8_20 := job8.block.steps[20]'(by decide +kernel)
theorem s8_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_20 :=
  S8FlexTree.price_substep r job8 _ s8_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K20End23D2.paid pe)
def s8_21 := job8.block.steps[21]'(by decide +kernel)
theorem s8_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_21 :=
  S8FlexTree.price_substep r job8 _ s8_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K20End23D2.paid pe)
def s8_22 := job8.block.steps[22]'(by decide +kernel)
theorem s8_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_22 :=
  S8FlexTree.price_substep r job8 _ s8_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K20End23D2.paid pe)
def s8_23 := job8.block.steps[23]'(by decide +kernel)
theorem s8_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_23 :=
  S8FlexTree.price_substep r job8 _ s8_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K20End23D2.paid pe)
def s8_24 := job8.block.steps[24]'(by decide +kernel)
theorem s8_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_24 :=
  S8FlexTree.price_substep r job8 _ s8_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K24End27D2.paid pe)
def s8_25 := job8.block.steps[25]'(by decide +kernel)
theorem s8_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_25 :=
  S8FlexTree.price_substep r job8 _ s8_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K24End27D2.paid pe)
def s8_26 := job8.block.steps[26]'(by decide +kernel)
theorem s8_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_26 :=
  S8FlexTree.price_substep r job8 _ s8_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K24End27D2.paid pe)
def s8_27 := job8.block.steps[27]'(by decide +kernel)
theorem s8_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_27 :=
  S8FlexTree.price_substep r job8 _ s8_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K24End27D2.paid pe)
def s8_28 := job8.block.steps[28]'(by decide +kernel)
theorem s8_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_28 :=
  S8FlexTree.price_substep r job8 _ s8_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K28End31D2.paid pe)
def s8_29 := job8.block.steps[29]'(by decide +kernel)
theorem s8_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_29 :=
  S8FlexTree.price_substep r job8 _ s8_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K28End31D2.paid pe)
def s8_30 := job8.block.steps[30]'(by decide +kernel)
theorem s8_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_30 :=
  S8FlexTree.price_substep r job8 _ s8_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K28End31D2.paid pe)
def s8_31 := job8.block.steps[31]'(by decide +kernel)
theorem s8_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_31 :=
  S8FlexTree.price_substep r job8 _ s8_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K28End31D2.paid pe)
def s8_32 := job8.block.steps[32]'(by decide +kernel)
theorem s8_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_32 :=
  S8FlexTree.price_substep r job8 _ s8_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K32End34D2.paid pe)
def s8_33 := job8.block.steps[33]'(by decide +kernel)
theorem s8_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_33 :=
  S8FlexTree.price_substep r job8 _ s8_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ8K32End34D2.paid pe)
def s8_34 := job8.block.steps[34]'(by decide +kernel)
/-- plan block 8 (absolute), plan cells all; engine pair fee 0.0614055454, Lean charge ≤ 0.0614055454. -/
def b008_3 : PairBlock :=
  ⟨.square (666304889166666666666667820599/1924981760000000000000003328000) (332678381438923023/1000000000000000000) (56199250605835391/62500000000000000) (500248196220914151/500000000000000000),
   ⟨(10334971451/40000000000), (269267082129/1000000000000), (250000000000004241/250000000000000000), (21/50), (54237/250000), (166290157731509517/125000000000000000), (69947422830161/500000000000000000), 4, 365253898123, (163357070250897863/1000000000000000000), 20, [((53567/200000), (35961863628247501/1000000000000000000)), ((57351/200000), (104218937011884867/1000000000000000000)), ((12227/40000), (84056595196523671/500000000000000000))]⟩,
   (248682894166666666666667094901/962490880000000000000001664000), 700, (61405545394926849/1000000000000000000)⟩

theorem b008_3_check : b008_3.check r 237 = true := by decide +kernel

def b008_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (91381752911945062499/312500000000000000000), (21/50), (1000000000000016963839378322881/1000000000000000000000000000000), (83249468168619951081434701251/62500000000000000000000000000), (177277126682972855099583/250000000000000000000000000000)⟩
theorem b008_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332678381438923023/1000000000000000000):ℚ):ℝ)*ℓ + (((56199250605835391/62500000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((666304889166666666666667820599/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((248682894166666666666667094901/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3068/25) b008_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3068/25) b008_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332678381438923023/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3068/25) b008_3_w := by decide +kernel
  have ed : ((56199250605835391/62500000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (666304889166666666666667820599/1924981760000000000000003328000) (248682894166666666666667094901/962490880000000000000001664000) (3068/25) b008_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s8_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_34 :=
  LocalHeight.absolute pe context job8 s8_34 b008_3 (666304889166666666666667820599/1924981760000000000000003328000) (500248196220914151/500000000000000000) ⟨(332678381438923023/1000000000000000000),(56199250605835391/62500000000000000),(5449584387534959/100000000000000000),(2941396067378789121/1000000000000000000),(3857557516567703/1000000000000000000)⟩ ⟨(666304889166666666666667820599/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(5)⟩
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
/-- plan block 9 (absolute), plan cells all; engine pair fee 0.0458655015, Lean charge ≤ 0.0458655015. -/
def b009_4 : PairBlock :=
  ⟨.square (328450753166666666666667235687/962490880000000000000001664000) (166193293590688967/500000000000000000) (490669946670546711/500000000000000000) (500248196220914151/500000000000000000),
   ⟨(16829192633/62500000000), (141441538473/500000000000), (1000000000000004457/1000000000000000000), (21/50), (102347/500000), (66461435529605751/50000000000000000), (46188156798083/200000000000000000), 4, 81189168308, (163357071187282543/1000000000000000000), 20, [((275777/1000000), (5972202680442407/250000000000000000)), ((288797/1000000), (70020261756701287/1000000000000000000)), ((150909/500000), (57060214652980897/500000000000000000))]⟩,
   (259167110833333333333333779401/962490880000000000000001664000), 700, (45865501517874423/1000000000000000000)⟩

theorem b009_4_check : b009_4.check r 237 = true := by decide +kernel

def b009_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1184569216098423890403/5000000000000000000000), (21/50), (500000000000002228152786818351/500000000000000000000000000000), (332997402131293933517861600331/250000000000000000000000000000), (865956235355494046133223/1000000000000000000000000000000)⟩
theorem b009_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166193293590688967/500000000000000000):ℚ):ℝ)*ℓ + (((490669946670546711/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((328450753166666666666667235687/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((259167110833333333333333779401/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3068/25) b009_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3068/25) b009_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166193293590688967/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3068/25) b009_4_w := by decide +kernel
  have ed : ((490669946670546711/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (328450753166666666666667235687/962490880000000000000001664000) (259167110833333333333333779401/962490880000000000000001664000) (3068/25) b009_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  LocalHeight.absolute pe context job9 s9_0 b009_4 (328450753166666666666667235687/962490880000000000000001664000) (500248196220914151/500000000000000000) ⟨(166193293590688967/500000000000000000),(490669946670546711/500000000000000000),(5087070039196953/1000000000000000000),(183634805191043217/62500000000000000),(8982403923373/25000000000000000)⟩ ⟨(328450753166666666666667235687/962490880000000000000001664000),0,(7638220231743349/50000000000000000),(1000000),(5)⟩
    b009_4_check rfl (b009_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K8End11D2.paid pe)
def s9_9 := job9.block.steps[9]'(by decide +kernel)
theorem s9_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_9 :=
  S8FlexTree.price_substep r job9 _ s9_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K8End11D2.paid pe)
def s9_10 := job9.block.steps[10]'(by decide +kernel)
theorem s9_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_10 :=
  S8FlexTree.price_substep r job9 _ s9_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K8End11D2.paid pe)
def s9_11 := job9.block.steps[11]'(by decide +kernel)
theorem s9_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_11 :=
  S8FlexTree.price_substep r job9 _ s9_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K8End11D2.paid pe)
def s9_12 := job9.block.steps[12]'(by decide +kernel)
theorem s9_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_12 :=
  S8FlexTree.price_substep r job9 _ s9_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K12End15D2.paid pe)
def s9_13 := job9.block.steps[13]'(by decide +kernel)
theorem s9_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_13 :=
  S8FlexTree.price_substep r job9 _ s9_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K12End15D2.paid pe)
def s9_14 := job9.block.steps[14]'(by decide +kernel)
theorem s9_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_14 :=
  S8FlexTree.price_substep r job9 _ s9_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K12End15D2.paid pe)
def s9_15 := job9.block.steps[15]'(by decide +kernel)
theorem s9_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_15 :=
  S8FlexTree.price_substep r job9 _ s9_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K12End15D2.paid pe)
def s9_16 := job9.block.steps[16]'(by decide +kernel)
theorem s9_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_16 :=
  S8FlexTree.price_substep r job9 _ s9_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K16End19D2.paid pe)
def s9_17 := job9.block.steps[17]'(by decide +kernel)
theorem s9_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_17 :=
  S8FlexTree.price_substep r job9 _ s9_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K16End19D2.paid pe)
def s9_18 := job9.block.steps[18]'(by decide +kernel)
theorem s9_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_18 :=
  S8FlexTree.price_substep r job9 _ s9_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K16End19D2.paid pe)
def s9_19 := job9.block.steps[19]'(by decide +kernel)
theorem s9_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_19 :=
  S8FlexTree.price_substep r job9 _ s9_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K16End19D2.paid pe)
def s9_20 := job9.block.steps[20]'(by decide +kernel)
theorem s9_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_20 :=
  S8FlexTree.price_substep r job9 _ s9_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K20End23D2.paid pe)
def s9_21 := job9.block.steps[21]'(by decide +kernel)
theorem s9_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_21 :=
  S8FlexTree.price_substep r job9 _ s9_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K20End23D2.paid pe)
def s9_22 := job9.block.steps[22]'(by decide +kernel)
theorem s9_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_22 :=
  S8FlexTree.price_substep r job9 _ s9_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K20End23D2.paid pe)
def s9_23 := job9.block.steps[23]'(by decide +kernel)
theorem s9_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_23 :=
  S8FlexTree.price_substep r job9 _ s9_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K20End23D2.paid pe)
def s9_24 := job9.block.steps[24]'(by decide +kernel)
theorem s9_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_24 :=
  S8FlexTree.price_substep r job9 _ s9_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K24End27D2.paid pe)
def s9_25 := job9.block.steps[25]'(by decide +kernel)
theorem s9_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_25 :=
  S8FlexTree.price_substep r job9 _ s9_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K24End27D2.paid pe)
def s9_26 := job9.block.steps[26]'(by decide +kernel)
theorem s9_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_26 :=
  S8FlexTree.price_substep r job9 _ s9_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K24End27D2.paid pe)
def s9_27 := job9.block.steps[27]'(by decide +kernel)
theorem s9_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_27 :=
  S8FlexTree.price_substep r job9 _ s9_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K24End27D2.paid pe)
def s9_28 := job9.block.steps[28]'(by decide +kernel)
theorem s9_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_28 :=
  S8FlexTree.price_substep r job9 _ s9_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K28End31D2.paid pe)
def s9_29 := job9.block.steps[29]'(by decide +kernel)
theorem s9_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_29 :=
  S8FlexTree.price_substep r job9 _ s9_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K28End31D2.paid pe)
def s9_30 := job9.block.steps[30]'(by decide +kernel)
theorem s9_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_30 :=
  S8FlexTree.price_substep r job9 _ s9_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K28End31D2.paid pe)
def s9_31 := job9.block.steps[31]'(by decide +kernel)
theorem s9_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_31 :=
  S8FlexTree.price_substep r job9 _ s9_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K28End31D2.paid pe)
def s9_32 := job9.block.steps[32]'(by decide +kernel)
theorem s9_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_32 :=
  S8FlexTree.price_substep r job9 _ s9_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K32End35D2.paid pe)
def s9_33 := job9.block.steps[33]'(by decide +kernel)
theorem s9_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_33 :=
  S8FlexTree.price_substep r job9 _ s9_33 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K32End35D2.paid pe)
def s9_34 := job9.block.steps[34]'(by decide +kernel)
theorem s9_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_34 :=
  S8FlexTree.price_substep r job9 _ s9_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K32End35D2.paid pe)
def s9_35 := job9.block.steps[35]'(by decide +kernel)
theorem s9_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_35 :=
  S8FlexTree.price_substep r job9 _ s9_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K32End35D2.paid pe)
def s9_36 := job9.block.steps[36]'(by decide +kernel)
theorem s9_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_36 :=
  S8FlexTree.price_substep r job9 _ s9_36 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K36End39D2.paid pe)
def s9_37 := job9.block.steps[37]'(by decide +kernel)
theorem s9_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_37 :=
  S8FlexTree.price_substep r job9 _ s9_37 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K36End39D2.paid pe)
def s9_38 := job9.block.steps[38]'(by decide +kernel)
theorem s9_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_38 :=
  S8FlexTree.price_substep r job9 _ s9_38 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K36End39D2.paid pe)
def s9_39 := job9.block.steps[39]'(by decide +kernel)
theorem s9_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_39 :=
  S8FlexTree.price_substep r job9 _ s9_39 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K36End39D2.paid pe)
def s9_40 := job9.block.steps[40]'(by decide +kernel)
theorem s9_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_40 :=
  S8FlexTree.price_substep r job9 _ s9_40 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K40End43D2.paid pe)
def s9_41 := job9.block.steps[41]'(by decide +kernel)
theorem s9_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_41 :=
  S8FlexTree.price_substep r job9 _ s9_41 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K40End43D2.paid pe)
def s9_42 := job9.block.steps[42]'(by decide +kernel)
theorem s9_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_42 :=
  S8FlexTree.price_substep r job9 _ s9_42 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K40End43D2.paid pe)
def s9_43 := job9.block.steps[43]'(by decide +kernel)
theorem s9_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_43 :=
  S8FlexTree.price_substep r job9 _ s9_43 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ9K40End43D2.paid pe)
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
/-- plan block 10 (absolute), plan cells all; engine pair fee 0.0269859539, Lean charge ≤ 0.0269859539. -/
def b010_5 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (328869100122863477/1000000000000000000) (1090208832298054043/1000000000000000000) (500248196220914151/500000000000000000),
   ⟨(56576615389/200000000000), (299222270727/1000000000000), (1000000000000000839/1000000000000000000), (21/50), (47429/250000), (82930365130285383/62500000000000000), (106544956571539/250000000000000000), 4, 12918775044, (81678538775002039/500000000000000000), 20, [((142881/500000), (5062819972141347/500000000000000000)), ((291521/1000000), (3007838776254903/100000000000000000)), ((297279/1000000), (49637435188199881/1000000000000000000))]⟩,
   (136136190833333333333333567513/481245440000000000000000832000), 700, (13492976952318779/500000000000000000)⟩

theorem b010_5_check : b010_5.check r 237 = true := by decide +kernel

def b010_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (408381411055018199193/2500000000000000000000), (21/50), (1000000000000000838085790973063/1000000000000000000000000000000), (332996371271333873275941606537/250000000000000000000000000000), (1209576222042241352797821/1000000000000000000000000000000)⟩
theorem b010_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((328869100122863477/1000000000000000000):ℚ):ℝ)*ℓ + (((1090208832298054043/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((136136190833333333333333567513/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3068/25) b010_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3068/25) b010_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((328869100122863477/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3068/25) b010_5_w := by decide +kernel
  have ed : ((1090208832298054043/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (136136190833333333333333567513/481245440000000000000000832000) (3068/25) b010_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  LocalHeight.absolute pe context job10 s10_0 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(320022311427057/125000000000000000),(2961073792299288947/1000000000000000000),(2869546893059/15625000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(27093395972617077/250000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K8End11D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K8End11D2.paid pe)
def s10_10 := job10.block.steps[10]'(by decide +kernel)
theorem s10_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_10 :=
  S8FlexTree.price_substep r job10 _ s10_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K8End11D2.paid pe)
def s10_11 := job10.block.steps[11]'(by decide +kernel)
theorem s10_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_11 :=
  S8FlexTree.price_substep r job10 _ s10_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K8End11D2.paid pe)
def s10_12 := job10.block.steps[12]'(by decide +kernel)
theorem s10_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_12 :=
  S8FlexTree.price_substep r job10 _ s10_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K12End15D2.paid pe)
def s10_13 := job10.block.steps[13]'(by decide +kernel)
theorem s10_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_13 :=
  S8FlexTree.price_substep r job10 _ s10_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K12End15D2.paid pe)
def s10_14 := job10.block.steps[14]'(by decide +kernel)
theorem s10_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_14 :=
  S8FlexTree.price_substep r job10 _ s10_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K12End15D2.paid pe)
def s10_15 := job10.block.steps[15]'(by decide +kernel)
theorem s10_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_15 :=
  S8FlexTree.price_substep r job10 _ s10_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K12End15D2.paid pe)
def s10_16 := job10.block.steps[16]'(by decide +kernel)
theorem s10_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_16 :=
  S8FlexTree.price_substep r job10 _ s10_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K16End19D2.paid pe)
def s10_17 := job10.block.steps[17]'(by decide +kernel)
theorem s10_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_17 :=
  S8FlexTree.price_substep r job10 _ s10_17 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K16End19D2.paid pe)
def s10_18 := job10.block.steps[18]'(by decide +kernel)
theorem s10_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_18 :=
  S8FlexTree.price_substep r job10 _ s10_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K16End19D2.paid pe)
def s10_19 := job10.block.steps[19]'(by decide +kernel)
theorem s10_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_19 :=
  S8FlexTree.price_substep r job10 _ s10_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K16End19D2.paid pe)
def s10_20 := job10.block.steps[20]'(by decide +kernel)
theorem s10_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_20 :=
  S8FlexTree.price_substep r job10 _ s10_20 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K20End23D2.paid pe)
def s10_21 := job10.block.steps[21]'(by decide +kernel)
theorem s10_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_21 :=
  S8FlexTree.price_substep r job10 _ s10_21 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K20End23D2.paid pe)
def s10_22 := job10.block.steps[22]'(by decide +kernel)
theorem s10_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_22 :=
  S8FlexTree.price_substep r job10 _ s10_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K20End23D2.paid pe)
def s10_23 := job10.block.steps[23]'(by decide +kernel)
theorem s10_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_23 :=
  S8FlexTree.price_substep r job10 _ s10_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K20End23D2.paid pe)
def s10_24 := job10.block.steps[24]'(by decide +kernel)
theorem s10_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_24 :=
  S8FlexTree.price_substep r job10 _ s10_24 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K24End27D2.paid pe)
def s10_25 := job10.block.steps[25]'(by decide +kernel)
theorem s10_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_25 :=
  S8FlexTree.price_substep r job10 _ s10_25 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K24End27D2.paid pe)
def s10_26 := job10.block.steps[26]'(by decide +kernel)
theorem s10_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_26 :=
  S8FlexTree.price_substep r job10 _ s10_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K24End27D2.paid pe)
def s10_27 := job10.block.steps[27]'(by decide +kernel)
theorem s10_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_27 :=
  S8FlexTree.price_substep r job10 _ s10_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K24End27D2.paid pe)
def s10_28 := job10.block.steps[28]'(by decide +kernel)
theorem s10_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_28 :=
  S8FlexTree.price_substep r job10 _ s10_28 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K28End31D2.paid pe)
def s10_29 := job10.block.steps[29]'(by decide +kernel)
theorem s10_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_29 :=
  S8FlexTree.price_substep r job10 _ s10_29 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K28End31D2.paid pe)
def s10_30 := job10.block.steps[30]'(by decide +kernel)
theorem s10_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_30 :=
  LocalHeight.absolute pe context job10 s10_30 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(24287058730094307/1000000000000000000),(2961073792299288947/1000000000000000000),(1742199876245031/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(333791885542906433/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_31 := job10.block.steps[31]'(by decide +kernel)
theorem s10_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_31 :=
  S8FlexTree.price_substep r job10 _ s10_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K28End31D2.paid pe)
def s10_32 := job10.block.steps[32]'(by decide +kernel)
theorem s10_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_32 :=
  S8FlexTree.price_substep r job10 _ s10_32 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K32End35D2.paid pe)
def s10_33 := job10.block.steps[33]'(by decide +kernel)
theorem s10_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_33 :=
  LocalHeight.absolute pe context job10 s10_33 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(15681209243092767/500000000000000000),(2961073792299288947/1000000000000000000),(562435350988723/250000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(379308946363504029/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_34 := job10.block.steps[34]'(by decide +kernel)
theorem s10_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_34 :=
  LocalHeight.absolute pe context job10 s10_34 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(33007791707246147/1000000000000000000),(2961073792299288947/1000000000000000000),(9471080259913/4000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(194565821761286041/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_35 := job10.block.steps[35]'(by decide +kernel)
theorem s10_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_35 :=
  S8FlexTree.price_substep r job10 _ s10_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K32End35D2.paid pe)
def s10_36 := job10.block.steps[36]'(by decide +kernel)
theorem s10_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_36 :=
  S8FlexTree.price_substep r job10 _ s10_36 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K36End39D2.paid pe)
def s10_37 := job10.block.steps[37]'(by decide +kernel)
theorem s10_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_37 :=
  LocalHeight.absolute pe context job10 s10_37 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(42623694714616373/1000000000000000000),(2961073792299288947/1000000000000000000),(3057554085991303/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(44219503257598649/100000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_38 := job10.block.steps[38]'(by decide +kernel)
theorem s10_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_38 :=
  LocalHeight.absolute pe context job10 s10_38 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(1401870958183021/31250000000000000),(2961073792299288947/1000000000000000000),(3217963195296777/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(453646246505635239/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_39 := job10.block.steps[39]'(by decide +kernel)
theorem s10_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_39 :=
  S8FlexTree.price_substep r job10 _ s10_39 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K36End39D2.paid pe)
def s10_40 := job10.block.steps[40]'(by decide +kernel)
theorem s10_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_40 :=
  S8FlexTree.price_substep r job10 _ s10_40 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K40End43D2.paid pe)
def s10_41 := job10.block.steps[41]'(by decide +kernel)
theorem s10_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_41 :=
  LocalHeight.absolute pe context job10 s10_41 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(11588708728775479/200000000000000000),(2961073792299288947/1000000000000000000),(1039125771541807/250000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(257786899732129947/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_42 := job10.block.steps[42]'(by decide +kernel)
theorem s10_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_42 :=
  LocalHeight.absolute pe context job10 s10_42 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(60996662590703657/1000000000000000000),(2961073792299288947/1000000000000000000),(2187757257843777/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(264491277539942923/500000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_43 := job10.block.steps[43]'(by decide +kernel)
theorem s10_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_43 :=
  S8FlexTree.price_substep r job10 _ s10_43 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K40End43D2.paid pe)
def s10_44 := job10.block.steps[44]'(by decide +kernel)
theorem s10_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_44 :=
  S8FlexTree.price_substep r job10 _ s10_44 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K44End47D2.paid pe)
def s10_45 := job10.block.steps[45]'(by decide +kernel)
theorem s10_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_45 :=
  LocalHeight.absolute pe context job10 s10_45 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(78851721916693093/1000000000000000000),(2961073792299288947/1000000000000000000),(2828161731966891/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(150360552473874599/250000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_46 := job10.block.steps[46]'(by decide +kernel)
theorem s10_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_46 :=
  LocalHeight.absolute pe context job10 s10_46 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(83006519345951969/1000000000000000000),(2961073792299288947/1000000000000000000),(2977181167533799/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(617084183203278541/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_47 := job10.block.steps[47]'(by decide +kernel)
theorem s10_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_47 :=
  S8FlexTree.price_substep r job10 _ s10_47 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K44End47D2.paid pe)
def s10_48 := job10.block.steps[48]'(by decide +kernel)
theorem s10_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_48 :=
  S8FlexTree.price_substep r job10 _ s10_48 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K48End51D2.paid pe)
def s10_49 := job10.block.steps[49]'(by decide +kernel)
theorem s10_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_49 :=
  LocalHeight.absolute pe context job10 s10_49 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(107304345889526553/1000000000000000000),(2961073792299288947/1000000000000000000),(1924333656525081/250000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(701611936486808293/1000000000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_50 := job10.block.steps[50]'(by decide +kernel)
theorem s10_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_50 :=
  LocalHeight.absolute pe context job10 s10_50 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(22591669646463569/200000000000000000),(2961073792299288947/1000000000000000000),(1012864621125033/125000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(11247797939614677/15625000000000000),(1000000),(5)⟩
    b010_5_check rfl (b010_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s10_51 := job10.block.steps[51]'(by decide +kernel)
theorem s10_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_51 :=
  S8FlexTree.price_substep r job10 _ s10_51 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K48End51D2.paid pe)
def s10_52 := job10.block.steps[52]'(by decide +kernel)
theorem s10_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_52 :=
  S8FlexTree.price_substep r job10 _ s10_52 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ10K52End53D2.paid pe)
def s10_53 := job10.block.steps[53]'(by decide +kernel)
theorem s10_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_53 :=
  LocalHeight.absolute pe context job10 s10_53 b010_5 (40073448833333333333333402789/120311360000000000000000208000) (500248196220914151/500000000000000000) ⟨(328869100122863477/1000000000000000000),(1090208832298054043/1000000000000000000),(70314445337165371/500000000000000000),(2961073792299288947/1000000000000000000),(10087826552076837/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(803203493513730217/1000000000000000000),(1000000),(5)⟩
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
/-- plan block 11 (absolute), plan cells all; engine pair fee 0.010051301, Lean charge ≤ 0.010051301. -/
def b011_6 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (321328548148156899/1000000000000000000) (1222519201070096229/1000000000000000000) (500248196220914151/500000000000000000),
   ⟨(149611135363/500000000000), (321007862433/1000000000000), (1000000000000000113/1000000000000000000), (21/50), (85327/500000), (10319111339348061/7812500000000000), (29046220217313/31250000000000000), 3, 1245320645, (81662237708440419/500000000000000000), 20, [((149611135363/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (5025650522457173/500000000000000000)⟩

theorem b011_6_check : b011_6.check r 237 = true := by decide +kernel

def b011_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (147899434046596643883/2000000000000000000000), (21/50), (100000000000000011284042024677/100000000000000000000000000000), (332994334074083301563581847133/250000000000000000000000000000), (1888641972232812139384289/1000000000000000000000000000000)⟩
theorem b011_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321328548148156899/1000000000000000000):ℚ):ℝ)*ℓ + (((1222519201070096229/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3068/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3068/25) b011_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3068/25) b011_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321328548148156899/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3068/25) b011_6_w := by decide +kernel
  have ed : ((1222519201070096229/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (1384609166666666666666669047/4627360000000000000000008000) (3068/25) b011_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  LocalHeight.absolute pe context job11 s11_0 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(692501194544909/1000000000000000000),(2948127688847657/976562500000000),(12908144356549/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(5636358086864433/100000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  S8FlexTree.price_substep r job11 _ s11_8 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K8End11D2.paid pe)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  S8FlexTree.price_substep r job11 _ s11_9 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K8End11D2.paid pe)
def s11_10 := job11.block.steps[10]'(by decide +kernel)
theorem s11_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_10 :=
  S8FlexTree.price_substep r job11 _ s11_10 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K8End11D2.paid pe)
def s11_11 := job11.block.steps[11]'(by decide +kernel)
theorem s11_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_11 :=
  S8FlexTree.price_substep r job11 _ s11_11 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K8End11D2.paid pe)
def s11_12 := job11.block.steps[12]'(by decide +kernel)
theorem s11_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_12 :=
  S8FlexTree.price_substep r job11 _ s11_12 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K12End15D2.paid pe)
def s11_13 := job11.block.steps[13]'(by decide +kernel)
theorem s11_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_13 :=
  S8FlexTree.price_substep r job11 _ s11_13 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K12End15D2.paid pe)
def s11_14 := job11.block.steps[14]'(by decide +kernel)
theorem s11_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_14 :=
  S8FlexTree.price_substep r job11 _ s11_14 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K12End15D2.paid pe)
def s11_15 := job11.block.steps[15]'(by decide +kernel)
theorem s11_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_15 :=
  S8FlexTree.price_substep r job11 _ s11_15 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K12End15D2.paid pe)
def s11_16 := job11.block.steps[16]'(by decide +kernel)
theorem s11_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_16 :=
  S8FlexTree.price_substep r job11 _ s11_16 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K16End19D2.paid pe)
def s11_17 := job11.block.steps[17]'(by decide +kernel)
theorem s11_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_17 :=
  LocalHeight.absolute pe context job11 s11_17 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(2486529634813579/1000000000000000000),(2948127688847657/976562500000000),(185394530584763/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(106803413467164393/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_18 := job11.block.steps[18]'(by decide +kernel)
theorem s11_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_18 :=
  S8FlexTree.price_substep r job11 _ s11_18 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K16End19D2.paid pe)
def s11_19 := job11.block.steps[19]'(by decide +kernel)
theorem s11_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_19 :=
  S8FlexTree.price_substep r job11 _ s11_19 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K16End19D2.paid pe)
def s11_20 := job11.block.steps[20]'(by decide +kernel)
theorem s11_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_20 :=
  LocalHeight.absolute pe context job11 s11_20 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(80272773920433/25000000000000000),(2948127688847657/976562500000000),(29925509495951/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(121367510670202783/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_21 := job11.block.steps[21]'(by decide +kernel)
theorem s11_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_21 :=
  LocalHeight.absolute pe context job11 s11_21 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(3379365660203299/1000000000000000000),(2948127688847657/976562500000000),(125981991422079/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(24902095956407657/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_22 := job11.block.steps[22]'(by decide +kernel)
theorem s11_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_22 :=
  S8FlexTree.price_substep r job11 _ s11_22 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K20End23D2.paid pe)
def s11_23 := job11.block.steps[23]'(by decide +kernel)
theorem s11_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_23 :=
  S8FlexTree.price_substep r job11 _ s11_23 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K20End23D2.paid pe)
def s11_24 := job11.block.steps[24]'(by decide +kernel)
theorem s11_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_24 :=
  LocalHeight.absolute pe context job11 s11_24 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(872769990231987/200000000000000000),(2948127688847657/976562500000000),(325366688540711/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(70744588084464559/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_25 := job11.block.steps[25]'(by decide +kernel)
theorem s11_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_25 :=
  LocalHeight.absolute pe context job11 s11_25 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(4592791537840437/1000000000000000000),(2948127688847657/976562500000000),(17121823510771/50000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(145153221908207631/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_26 := job11.block.steps[26]'(by decide +kernel)
theorem s11_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_26 :=
  S8FlexTree.price_substep r job11 _ s11_26 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K24End27D2.paid pe)
def s11_27 := job11.block.steps[27]'(by decide +kernel)
theorem s11_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_27 :=
  S8FlexTree.price_substep r job11 _ s11_27 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K24End27D2.paid pe)
def s11_28 := job11.block.steps[28]'(by decide +kernel)
theorem s11_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_28 :=
  LocalHeight.absolute pe context job11 s11_28 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(1482693435939619/250000000000000000),(2948127688847657/976562500000000),(110548955342631/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(41236709195101783/250000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_29 := job11.block.steps[29]'(by decide +kernel)
theorem s11_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_29 :=
  LocalHeight.absolute pe context job11 s11_29 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(124838423722337/20000000000000000),(2948127688847657/976562500000000),(232697417325167/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(169218349067616553/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_30 := job11.block.steps[30]'(by decide +kernel)
theorem s11_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_30 :=
  S8FlexTree.price_substep r job11 _ s11_30 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K28End31D2.paid pe)
def s11_31 := job11.block.steps[31]'(by decide +kernel)
theorem s11_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_31 :=
  S8FlexTree.price_substep r job11 _ s11_31 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K28End31D2.paid pe)
def s11_32 := job11.block.steps[32]'(by decide +kernel)
theorem s11_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_32 :=
  LocalHeight.absolute pe context job11 s11_32 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(4030165747370103/500000000000000000),(2948127688847657/976562500000000),(600974688941109/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(96146785572411163/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_33 := job11.block.steps[33]'(by decide +kernel)
theorem s11_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_33 :=
  LocalHeight.absolute pe context job11 s11_33 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(4241601188807101/500000000000000000),(2948127688847657/976562500000000),(9882871119813/15625000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(197273262589223847/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_34 := job11.block.steps[34]'(by decide +kernel)
theorem s11_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_34 :=
  S8FlexTree.price_substep r job11 _ s11_34 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K32End35D2.paid pe)
def s11_35 := job11.block.steps[35]'(by decide +kernel)
theorem s11_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_35 :=
  S8FlexTree.price_substep r job11 _ s11_35 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K32End35D2.paid pe)
def s11_36 := job11.block.steps[36]'(by decide +kernel)
theorem s11_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_36 :=
  LocalHeight.absolute pe context job11 s11_36 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(5477273844198993/500000000000000000),(2948127688847657/976562500000000),(102095768235797/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(224174153475012623/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_37 := job11.block.steps[37]'(by decide +kernel)
theorem s11_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_37 :=
  LocalHeight.absolute pe context job11 s11_37 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(5764629225023033/500000000000000000),(2948127688847657/976562500000000),(42980816082189/50000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(57494858487607701/250000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_38 := job11.block.steps[38]'(by decide +kernel)
theorem s11_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_38 :=
  S8FlexTree.price_substep r job11 _ s11_38 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K36End39D2.paid pe)
def s11_39 := job11.block.steps[39]'(by decide +kernel)
theorem s11_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_39 :=
  S8FlexTree.price_substep r job11 _ s11_39 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K36End39D2.paid pe)
def s11_40 := job11.block.steps[40]'(by decide +kernel)
theorem s11_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_40 :=
  LocalHeight.absolute pe context job11 s11_40 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(1860998445530643/125000000000000000),(2948127688847657/976562500000000),(138755206613089/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(261340255875692331/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_41 := job11.block.steps[41]'(by decide +kernel)
theorem s11_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_41 :=
  LocalHeight.absolute pe context job11 s11_41 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(7834529608696063/500000000000000000),(2948127688847657/976562500000000),(14603475048323/12500000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(33513500097510007/125000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_42 := job11.block.steps[42]'(by decide +kernel)
theorem s11_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_42 :=
  S8FlexTree.price_substep r job11 _ s11_42 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K40End43D2.paid pe)
def s11_43 := job11.block.steps[43]'(by decide +kernel)
theorem s11_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_43 :=
  S8FlexTree.price_substep r job11 _ s11_43 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K40End43D2.paid pe)
def s11_44 := job11.block.steps[44]'(by decide +kernel)
theorem s11_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_44 :=
  LocalHeight.absolute pe context job11 s11_44 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(5058451065667251/250000000000000000),(2948127688847657/976562500000000),(1508623340217191/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(304668171073456061/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_45 := job11.block.steps[45]'(by decide +kernel)
theorem s11_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_45 :=
  LocalHeight.absolute pe context job11 s11_45 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(10647667316242709/500000000000000000),(2948127688847657/976562500000000),(1587770566881287/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(312557948541540693/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_46 := job11.block.steps[46]'(by decide +kernel)
theorem s11_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_46 :=
  S8FlexTree.price_substep r job11 _ s11_46 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K44End47D2.paid pe)
def s11_47 := job11.block.steps[47]'(by decide +kernel)
theorem s11_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_47 :=
  S8FlexTree.price_substep r job11 _ s11_47 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K44End47D2.paid pe)
def s11_48 := job11.block.steps[48]'(by decide +kernel)
theorem s11_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_48 :=
  LocalHeight.absolute pe context job11 s11_48 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(27499138696436723/1000000000000000000),(2948127688847657/976562500000000),(256290425757051/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(177589736709747887/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_49 := job11.block.steps[49]'(by decide +kernel)
theorem s11_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_49 :=
  LocalHeight.absolute pe context job11 s11_49 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(28941831849494377/1000000000000000000),(2948127688847657/976562500000000),(539472489577067/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(364377306578889591/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_50 := job11.block.steps[50]'(by decide +kernel)
theorem s11_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_50 :=
  S8FlexTree.price_substep r job11 _ s11_50 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K48End51D2.paid pe)
def s11_51 := job11.block.steps[51]'(by decide +kernel)
theorem s11_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_51 :=
  S8FlexTree.price_substep r job11 _ s11_51 context.adm context.deg (by decide +kernel) (Dyadic236PriceJ11K48End51D2.paid pe)
def s11_52 := job11.block.steps[52]'(by decide +kernel)
theorem s11_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_52 :=
  LocalHeight.absolute pe context job11 s11_52 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(7474646084632177/200000000000000000),(2948127688847657/976562500000000),(696632810416671/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(414065105304796389/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_53 := job11.block.steps[53]'(by decide +kernel)
theorem s11_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_53 :=
  LocalHeight.absolute pe context job11 s11_53 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(7866790029461451/200000000000000000),(2948127688847657/976562500000000),(2932721621936837/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(424787858281070441/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_54 := job11.block.steps[54]'(by decide +kernel)
theorem s11_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_54 :=
  LocalHeight.absolute pe context job11 s11_54 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(21784691612047861/500000000000000000),(2948127688847657/976562500000000),(1624256803057257/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(4470735938966203/10000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_55 := job11.block.steps[55]'(by decide +kernel)
theorem s11_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_55 :=
  LocalHeight.absolute pe context job11 s11_55 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(9652176541735247/200000000000000000),(2948127688847657/976562500000000),(3598309696418369/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(1838001995282399/3906250000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_56 := job11.block.steps[56]'(by decide +kernel)
theorem s11_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_56 :=
  LocalHeight.absolute pe context job11 s11_56 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(25396401823371783/500000000000000000),(2948127688847657/976562500000000),(3787088582146757/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(241356728445531349/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_57 := job11.block.steps[57]'(by decide +kernel)
theorem s11_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_57 :=
  LocalHeight.absolute pe context job11 s11_57 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(6682194661331889/125000000000000000),(2948127688847657/976562500000000),(3985771414645577/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(495213947973874601/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_58 := job11.block.steps[58]'(by decide +kernel)
theorem s11_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_58 :=
  LocalHeight.absolute pe context job11 s11_58 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(29617320036190153/500000000000000000),(2948127688847657/976562500000000),(1104127026762709/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(260643077335456391/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_59 := job11.block.steps[59]'(by decide +kernel)
theorem s11_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_59 :=
  LocalHeight.absolute pe context job11 s11_59 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(32820697133752283/500000000000000000),(2948127688847657/976562500000000),(2447096408337343/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(109750676917830607/200000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_60 := job11.block.steps[60]'(by decide +kernel)
theorem s11_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_60 :=
  LocalHeight.absolute pe context job11 s11_60 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(34550061372898083/500000000000000000),(2948127688847657/976562500000000),(322004628470043/62500000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(28151252816797569/50000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_61 := job11.block.steps[61]'(by decide +kernel)
theorem s11_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_61 :=
  LocalHeight.absolute pe context job11 s11_61 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(36370548011408177/500000000000000000),(2948127688847657/976562500000000),(5423543384546171/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(28883394887799583/50000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_62 := job11.block.steps[62]'(by decide +kernel)
theorem s11_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_62 :=
  LocalHeight.absolute pe context job11 s11_62 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(80608693792173207/1000000000000000000),(2948127688847657/976562500000000),(6010147933656641/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(608105953364944291/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_63 := job11.block.steps[63]'(by decide +kernel)
theorem s11_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_63 :=
  LocalHeight.absolute pe context job11 s11_63 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(44663621186311389/500000000000000000),(2948127688847657/976562500000000),(3330099496148843/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(64014782880333989/100000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_64 := job11.block.steps[64]'(by decide +kernel)
theorem s11_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_64 :=
  LocalHeight.absolute pe context job11 s11_64 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(9403400828655759/100000000000000000),(2948127688847657/976562500000000),(1402226668140801/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(82099554530579393/125000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_65 := job11.block.steps[65]'(by decide +kernel)
theorem s11_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_65 :=
  LocalHeight.absolute pe context job11 s11_65 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(12373597459707347/125000000000000000),(2948127688847657/976562500000000),(7380558865880537/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(42117376961003683/62500000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_66 := job11.block.steps[66]'(by decide +kernel)
theorem s11_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_66 :=
  LocalHeight.absolute pe context job11 s11_66 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(109695298341317919/1000000000000000000),(2948127688847657/976562500000000),(8178832079300293/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(354692760592632187/500000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_67 := job11.block.steps[67]'(by decide +kernel)
theorem s11_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_67 :=
  LocalHeight.absolute pe context job11 s11_67 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(24311964481983691/200000000000000000),(2948127688847657/976562500000000),(9063445654587413/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(746763945753948939/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_68 := job11.block.steps[68]'(by decide +kernel)
theorem s11_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_68 :=
  LocalHeight.absolute pe context job11 s11_68 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(63982481962916087/500000000000000000),(2948127688847657/976562500000000),(4770505061787531/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(766185365658490423/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_69 := job11.block.steps[69]'(by decide +kernel)
theorem s11_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_69 :=
  LocalHeight.absolute pe context job11 s11_69 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(5388304019504207/40000000000000000),(2948127688847657/976562500000000),(2510934517825653/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(786111887012095171/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s11_70 := job11.block.steps[70]'(by decide +kernel)
theorem s11_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_70 :=
  LocalHeight.absolute pe context job11 s11_70 b011_6 (25841947833333333333333378151/80207573333333333333333472000) (500248196220914151/500000000000000000) ⟨(321328548148156899/1000000000000000000),(1222519201070096229/1000000000000000000),(70314445337165371/500000000000000000),(2948127688847657/976562500000000),(2621306700732137/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(803203493513730217/1000000000000000000),(1000000),(5)⟩
    b011_6_check rfl (b011_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end ClosedCusp.Dyadic236.Exec
