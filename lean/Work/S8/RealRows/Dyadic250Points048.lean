import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices012
import S8.RealRows.Dyadic250Prices013
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s48_0 := job48.block.steps[0]'(by decide +kernel)
/-- plan block 48 (absolute), plan cells all; engine pair fee 0.0226576515, Lean charge ≤ 0.0226576515. -/
def b048_3 : PairBlock :=
  ⟨.square (40073448833333333333333402789/120311360000000000000000208000) (329774766999694671/1000000000000000000) (279610949677269223/250000000000000000) (100031602664659041/100000000000000000),
   ⟨(36041184359/125000000000), (299222270727/1000000000000), (1000000000000000053/1000000000000000000), (21/50), (186993/1000000), (13283685503224143/10000000000000000), (12104832258619/40000000000000000), 4, 36083083812, (32671414538475103/200000000000000000), 20, [((290301/1000000), (1703619877402243/250000000000000000)), ((73561/250000), (20305518880952557/1000000000000000000)), ((298187/1000000), (33616970250194127/1000000000000000000))]⟩,
   (7708735833333333333333346591/26735857777777777777777824000), 700, (354025804597787/15625000000000000)⟩

theorem b048_3_check : b048_3.check r 254 = true := by decide +kernel

def b048_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1442823847950398414117/10000000000000000000000), (21/50), (1000000000000000052651774434091/1000000000000000000000000000000), (83249595736741015580535222453/62500000000000000000000000000), (134754419661473154925849/250000000000000000000000000000)⟩
theorem b048_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329774766999694671/1000000000000000000):ℚ):ℝ)*ℓ + (((279610949677269223/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((40073448833333333333333402789/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((7708735833333333333333346591/26735857777777777777777824000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (40073448833333333333333402789/120311360000000000000000208000) (7708735833333333333333346591/26735857777777777777777824000) (130) b048_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (40073448833333333333333402789/120311360000000000000000208000) (7708735833333333333333346591/26735857777777777777777824000) (130) b048_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329774766999694671/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (40073448833333333333333402789/120311360000000000000000208000) (7708735833333333333333346591/26735857777777777777777824000) (130) b048_3_w := by decide +kernel
  have ed : ((279610949677269223/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (40073448833333333333333402789/120311360000000000000000208000) (7708735833333333333333346591/26735857777777777777777824000) (130) b048_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s48_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_0 :=
  LocalHeight.absolute pe context job48 s48_0 b048_3 (40073448833333333333333402789/120311360000000000000000208000) (100031602664659041/100000000000000000) ⟨(329774766999694671/1000000000000000000),(279610949677269223/250000000000000000),(8732054826760309/1000000000000000000),(591291411597267047/200000000000000000),(596021748225517/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(100072913651828459/500000000000000000),(1000000),(5)⟩
    b048_3_check rfl (b048_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s48_1 := job48.block.steps[1]'(by decide +kernel)
theorem s48_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_1 :=
  S8FlexTree.price_substep r job48 _ s48_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K0End3D2.paid pe)
def s48_2 := job48.block.steps[2]'(by decide +kernel)
theorem s48_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_2 :=
  S8FlexTree.price_substep r job48 _ s48_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K0End3D2.paid pe)
def s48_3 := job48.block.steps[3]'(by decide +kernel)
theorem s48_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_3 :=
  S8FlexTree.price_substep r job48 _ s48_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K0End3D2.paid pe)
def s48_4 := job48.block.steps[4]'(by decide +kernel)
theorem s48_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_4 :=
  S8FlexTree.price_substep r job48 _ s48_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K4End7D2.paid pe)
def s48_5 := job48.block.steps[5]'(by decide +kernel)
theorem s48_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_5 :=
  S8FlexTree.price_substep r job48 _ s48_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K4End7D2.paid pe)
def s48_6 := job48.block.steps[6]'(by decide +kernel)
theorem s48_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_6 :=
  S8FlexTree.price_substep r job48 _ s48_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K4End7D2.paid pe)
def s48_7 := job48.block.steps[7]'(by decide +kernel)
theorem s48_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_7 :=
  S8FlexTree.price_substep r job48 _ s48_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K4End7D2.paid pe)
def s48_8 := job48.block.steps[8]'(by decide +kernel)
theorem s48_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_8 :=
  S8FlexTree.price_substep r job48 _ s48_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K8End11D2.paid pe)
def s48_9 := job48.block.steps[9]'(by decide +kernel)
theorem s48_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_9 :=
  S8FlexTree.price_substep r job48 _ s48_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K8End11D2.paid pe)
def s48_10 := job48.block.steps[10]'(by decide +kernel)
theorem s48_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_10 :=
  S8FlexTree.price_substep r job48 _ s48_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K8End11D2.paid pe)
def s48_11 := job48.block.steps[11]'(by decide +kernel)
theorem s48_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_11 :=
  S8FlexTree.price_substep r job48 _ s48_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K8End11D2.paid pe)
def s48_12 := job48.block.steps[12]'(by decide +kernel)
theorem s48_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_12 :=
  S8FlexTree.price_substep r job48 _ s48_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K12End15D2.paid pe)
def s48_13 := job48.block.steps[13]'(by decide +kernel)
theorem s48_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_13 :=
  S8FlexTree.price_substep r job48 _ s48_13 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K12End15D2.paid pe)
def s48_14 := job48.block.steps[14]'(by decide +kernel)
theorem s48_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_14 :=
  S8FlexTree.price_substep r job48 _ s48_14 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K12End15D2.paid pe)
def s48_15 := job48.block.steps[15]'(by decide +kernel)
theorem s48_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_15 :=
  S8FlexTree.price_substep r job48 _ s48_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K12End15D2.paid pe)
def s48_16 := job48.block.steps[16]'(by decide +kernel)
theorem s48_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_16 :=
  S8FlexTree.price_substep r job48 _ s48_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K16End19D2.paid pe)
def s48_17 := job48.block.steps[17]'(by decide +kernel)
theorem s48_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_17 :=
  S8FlexTree.price_substep r job48 _ s48_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K16End19D2.paid pe)
def s48_18 := job48.block.steps[18]'(by decide +kernel)
theorem s48_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_18 :=
  S8FlexTree.price_substep r job48 _ s48_18 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K16End19D2.paid pe)
def s48_19 := job48.block.steps[19]'(by decide +kernel)
theorem s48_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_19 :=
  S8FlexTree.price_substep r job48 _ s48_19 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K16End19D2.paid pe)
def s48_20 := job48.block.steps[20]'(by decide +kernel)
theorem s48_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_20 :=
  S8FlexTree.price_substep r job48 _ s48_20 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K20End23D2.paid pe)
def s48_21 := job48.block.steps[21]'(by decide +kernel)
theorem s48_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_21 :=
  S8FlexTree.price_substep r job48 _ s48_21 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K20End23D2.paid pe)
def s48_22 := job48.block.steps[22]'(by decide +kernel)
theorem s48_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_22 :=
  S8FlexTree.price_substep r job48 _ s48_22 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K20End23D2.paid pe)
def s48_23 := job48.block.steps[23]'(by decide +kernel)
theorem s48_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_23 :=
  S8FlexTree.price_substep r job48 _ s48_23 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K20End23D2.paid pe)
def s48_24 := job48.block.steps[24]'(by decide +kernel)
theorem s48_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_24 :=
  S8FlexTree.price_substep r job48 _ s48_24 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K24End27D2.paid pe)
def s48_25 := job48.block.steps[25]'(by decide +kernel)
theorem s48_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_25 :=
  S8FlexTree.price_substep r job48 _ s48_25 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K24End27D2.paid pe)
def s48_26 := job48.block.steps[26]'(by decide +kernel)
theorem s48_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_26 :=
  S8FlexTree.price_substep r job48 _ s48_26 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K24End27D2.paid pe)
def s48_27 := job48.block.steps[27]'(by decide +kernel)
theorem s48_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_27 :=
  LocalHeight.absolute pe context job48 s48_27 b048_3 (40073448833333333333333402789/120311360000000000000000208000) (100031602664659041/100000000000000000) ⟨(329774766999694671/1000000000000000000),(279610949677269223/250000000000000000),(80969246084961571/1000000000000000000),(591291411597267047/200000000000000000),(2763349094886847/500000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(952288165232383/1562500000000000),(1000000),(5)⟩
    b048_3_check rfl (b048_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s48_28 := job48.block.steps[28]'(by decide +kernel)
theorem s48_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_28 :=
  S8FlexTree.price_substep r job48 _ s48_28 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K28End31D2.paid pe)
def s48_29 := job48.block.steps[29]'(by decide +kernel)
theorem s48_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_29 :=
  S8FlexTree.price_substep r job48 _ s48_29 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K28End31D2.paid pe)
def s48_30 := job48.block.steps[30]'(by decide +kernel)
theorem s48_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_30 :=
  S8FlexTree.price_substep r job48 _ s48_30 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K28End31D2.paid pe)
def s48_31 := job48.block.steps[31]'(by decide +kernel)
theorem s48_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_31 :=
  LocalHeight.absolute pe context job48 s48_31 b048_3 (40073448833333333333333402789/120311360000000000000000208000) (100031602664659041/100000000000000000) ⟨(329774766999694671/1000000000000000000),(279610949677269223/250000000000000000),(28162042017680809/250000000000000000),(591291411597267047/200000000000000000),(7688998683580671/1000000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(718870033236528957/1000000000000000000),(1000000),(5)⟩
    b048_3_check rfl (b048_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s48_32 := job48.block.steps[32]'(by decide +kernel)
theorem s48_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_32 :=
  S8FlexTree.price_substep r job48 _ s48_32 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K32End35D2.paid pe)
def s48_33 := job48.block.steps[33]'(by decide +kernel)
theorem s48_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_33 :=
  S8FlexTree.price_substep r job48 _ s48_33 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K32End35D2.paid pe)
def s48_34 := job48.block.steps[34]'(by decide +kernel)
theorem s48_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_34 :=
  S8FlexTree.price_substep r job48 _ s48_34 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ48K32End35D2.paid pe)
def s48_35 := job48.block.steps[35]'(by decide +kernel)
theorem s48_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job48 s48_35 :=
  LocalHeight.absolute pe context job48 s48_35 b048_3 (40073448833333333333333402789/120311360000000000000000208000) (100031602664659041/100000000000000000) ⟨(329774766999694671/1000000000000000000),(279610949677269223/250000000000000000),(7526214297382893/50000000000000000),(591291411597267047/200000000000000000),(1284287459264129/125000000000000000)⟩ ⟨(40073448833333333333333402789/120311360000000000000000208000),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b048_3_check rfl (b048_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid48 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job48.block.steps, PrimeHeightJob r job48 s := by
  intro s hs
  change s∈[s48_0,s48_1,s48_2,s48_3,s48_4,s48_5,s48_6,s48_7,s48_8,s48_9,s48_10,s48_11,s48_12,s48_13,s48_14,s48_15,s48_16,s48_17,s48_18,s48_19,s48_20,s48_21,s48_22,s48_23,s48_24,s48_25,s48_26,s48_27,s48_28,s48_29,s48_30,s48_31,s48_32,s48_33,s48_34,s48_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s48_0_paid pe
  · exact s48_1_paid pe
  · exact s48_2_paid pe
  · exact s48_3_paid pe
  · exact s48_4_paid pe
  · exact s48_5_paid pe
  · exact s48_6_paid pe
  · exact s48_7_paid pe
  · exact s48_8_paid pe
  · exact s48_9_paid pe
  · exact s48_10_paid pe
  · exact s48_11_paid pe
  · exact s48_12_paid pe
  · exact s48_13_paid pe
  · exact s48_14_paid pe
  · exact s48_15_paid pe
  · exact s48_16_paid pe
  · exact s48_17_paid pe
  · exact s48_18_paid pe
  · exact s48_19_paid pe
  · exact s48_20_paid pe
  · exact s48_21_paid pe
  · exact s48_22_paid pe
  · exact s48_23_paid pe
  · exact s48_24_paid pe
  · exact s48_25_paid pe
  · exact s48_26_paid pe
  · exact s48_27_paid pe
  · exact s48_28_paid pe
  · exact s48_29_paid pe
  · exact s48_30_paid pe
  · exact s48_31_paid pe
  · exact s48_32_paid pe
  · exact s48_33_paid pe
  · exact s48_34_paid pe
  · exact s48_35_paid pe
#print axioms paid48
def s49_0 := job49.block.steps[0]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0132479002, Lean charge ≤ 0.0132479002. -/
def b049_4 : PairBlock :=
  ⟨.square (157672741166666666666666940031/481245440000000000000000832000) (261061121407797/800000000000000) (23954525578302767/20000000000000000) (100031602664659041/100000000000000000),
   ⟨(149611135363/500000000000), (15505753329/50000000000), (1000000000000000013/1000000000000000000), (21/50), (1761/10000), (66308894735861067/50000000000000000), (97035088046311/200000000000000000), 4, 8755956074, (163357081147435799/1000000000000000000), 20, [((149611135363/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (1384609166666666666666669047/4627360000000000000000008000), 700, (6623950119013153/500000000000000000)⟩

theorem b049_4_check : b049_4.check r 254 = true := by decide +kernel

def b049_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (907128177406261112237/10000000000000000000000), (21/50), (500000000000000006388434837017/500000000000000000000000000000), (332997952507331860863443837181/250000000000000000000000000000), (682497556046378852054273/1000000000000000000000000000000)⟩
theorem b049_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((261061121407797/800000000000000):ℚ):ℝ)*ℓ + (((23954525578302767/20000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((157672741166666666666666940031/481245440000000000000000832000):ℚ)*ℓ)) (Real.exp (((1384609166666666666666669047/4627360000000000000000008000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (157672741166666666666666940031/481245440000000000000000832000) (1384609166666666666666669047/4627360000000000000000008000) (130) b049_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (157672741166666666666666940031/481245440000000000000000832000) (1384609166666666666666669047/4627360000000000000000008000) (130) b049_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((261061121407797/800000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (157672741166666666666666940031/481245440000000000000000832000) (1384609166666666666666669047/4627360000000000000000008000) (130) b049_4_w := by decide +kernel
  have ed : ((23954525578302767/20000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (157672741166666666666666940031/481245440000000000000000832000) (1384609166666666666666669047/4627360000000000000000008000) (130) b049_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_0 :=
  LocalHeight.absolute pe context job49 s49_0 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(9076667673391457/1000000000000000000),(1490781351807968811/500000000000000000),(630070311258551/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(204057015612458251/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_1 := job49.block.steps[1]'(by decide +kernel)
theorem s49_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_1 :=
  S8FlexTree.price_substep r job49 _ s49_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ49K0End3D2.paid pe)
def s49_2 := job49.block.steps[2]'(by decide +kernel)
theorem s49_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_2 :=
  S8FlexTree.price_substep r job49 _ s49_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ49K0End3D2.paid pe)
def s49_3 := job49.block.steps[3]'(by decide +kernel)
theorem s49_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_3 :=
  S8FlexTree.price_substep r job49 _ s49_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ49K0End3D2.paid pe)
def s49_4 := job49.block.steps[4]'(by decide +kernel)
theorem s49_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_4 :=
  LocalHeight.absolute pe context job49 s49_4 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(12562386223356581/1000000000000000000),(1490781351807968811/500000000000000000),(436018309952233/500000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(48012506576986937/200000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_5 := job49.block.steps[5]'(by decide +kernel)
theorem s49_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_5 :=
  LocalHeight.absolute pe context job49 s49_5 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(13261615310117463/1000000000000000000),(1490781351807968811/500000000000000000),(184114928229267/200000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(24665307050196461/100000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_6 := job49.block.steps[6]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0163531221, Lean charge ≤ 0.0163531221. -/
def b049_5 : PairBlock :=
  ⟨.square (5177/15600) (330267916702239477/1000000000000000000) (1184663984571584341/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(150208333333/500000000000), (301666666667/1000000000000), (1000000000000000011/1000000000000000000), (21/50), (179727/1000000), (165878083607767029/125000000000000000), (207305464077657/500000000000000000), 4, 14030649168, (163357076950369781/1000000000000000000), 20, [((150208333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (721/2400), 700, (8176561050807529/500000000000000000)⟩

theorem b049_5_check : b049_5.check r 254 = true := by decide +kernel

def b049_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (124424628394300833099/1250000000000000000000), (21/50), (1000000000000000010939334980157/1000000000000000000000000000000), (332998294996282513947418399551/250000000000000000000000000000), (568334572495350860533483/1000000000000000000000000000000)⟩
theorem b049_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((330267916702239477/1000000000000000000):ℚ):ℝ)*ℓ + (((1184663984571584341/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((5177/15600):ℚ)*ℓ)) (Real.exp (((721/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (5177/15600) (721/2400) (130) b049_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (5177/15600) (721/2400) (130) b049_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((330267916702239477/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (5177/15600) (721/2400) (130) b049_5_w := by decide +kernel
  have ed : ((1184663984571584341/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (5177/15600) (721/2400) (130) b049_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_6 :=
  LocalHeight.absolute pe context job49 s49_6 b049_5 (5177/15600) (100031602664659041/100000000000000000) ⟨(330267916702239477/1000000000000000000),(1184663984571584341/1000000000000000000),(67417902094896503/500000000000000000),(2947789855126975247/1000000000000000000),(9149160803426997/1000000000000000000)⟩ ⟨(5177/15600),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_5_check rfl (b049_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_7 := job49.block.steps[7]'(by decide +kernel)
theorem s49_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_7 :=
  LocalHeight.absolute pe context job49 s49_7 b049_5 (5177/15600) (100031602664659041/100000000000000000) ⟨(330267916702239477/1000000000000000000),(1184663984571584341/1000000000000000000),(7526214297382893/50000000000000000),(2947789855126975247/1000000000000000000),(10213688457834699/1000000000000000000)⟩ ⟨(5177/15600),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_5_check rfl (b049_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_8 := job49.block.steps[8]'(by decide +kernel)
theorem s49_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_8 :=
  LocalHeight.absolute pe context job49 s49_8 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(17386727519771901/1000000000000000000),(1490781351807968811/500000000000000000),(18858209474457/15625000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(282421163135014867/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_9 := job49.block.steps[9]'(by decide +kernel)
theorem s49_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_9 :=
  LocalHeight.absolute pe context job49 s49_9 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(1147155125275631/62500000000000000),(1490781351807968811/500000000000000000),(63705175762963/50000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(145087295016121281/500000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_10 := job49.block.steps[10]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0153976635, Lean charge ≤ 0.0153976635. -/
def b049_6 : PairBlock :=
  ⟨.square (20669/62400) (329829923866921937/1000000000000000000) (1193599220671806021/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(150833333333/500000000000), (302916666667/1000000000000), (100000000000000001/100000000000000000), (21/50), (178477/1000000), (66337386964476051/50000000000000000), (87537678507983/200000000000000000), 4, 11926277549, (163357078179703239/1000000000000000000), 20, [((150833333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (181/600), 700, (1539766347529563/100000000000000000)⟩

theorem b049_6_check : b049_6.check r 254 = true := by decide +kernel

def b049_6_w : Q5.RestrictedCheck.SlabWit := ⟨26, (467511709023224023211/5000000000000000000000), (21/50), (1000000000000000009298610749499/1000000000000000000000000000000), (332998248188098820185888494939/250000000000000000000000000000), (583937300393271370501687/1000000000000000000000000000000)⟩
theorem b049_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329829923866921937/1000000000000000000):ℚ):ℝ)*ℓ + (((1193599220671806021/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20669/62400):ℚ)*ℓ)) (Real.exp (((181/600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20669/62400) (181/600) (130) b049_6_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20669/62400) (181/600) (130) b049_6_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329829923866921937/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20669/62400) (181/600) (130) b049_6_w := by decide +kernel
  have ed : ((1193599220671806021/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20669/62400) (181/600) (130) b049_6_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_10 :=
  LocalHeight.absolute pe context job49 s49_10 b049_6 (20669/62400) (100031602664659041/100000000000000000) ⟨(329829923866921937/1000000000000000000),(1193599220671806021/1000000000000000000),(67417902094896503/500000000000000000),(368876431456275159/125000000000000000),(9169102674268133/1000000000000000000)⟩ ⟨(20669/62400),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_6_check rfl (b049_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_11 := job49.block.steps[11]'(by decide +kernel)
theorem s49_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_11 :=
  LocalHeight.absolute pe context job49 s49_11 b049_6 (20669/62400) (100031602664659041/100000000000000000) ⟨(329829923866921937/1000000000000000000),(1193599220671806021/1000000000000000000),(7526214297382893/50000000000000000),(368876431456275159/125000000000000000),(409438024601317/40000000000000000)⟩ ⟨(20669/62400),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_6_check rfl (b049_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_12 := job49.block.steps[12]'(by decide +kernel)
theorem s49_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_12 :=
  LocalHeight.absolute pe context job49 s49_12 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(6015940930170303/250000000000000000),(1490781351807968811/500000000000000000),(66816869992891/40000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(33225390246451153/100000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_13 := job49.block.steps[13]'(by decide +kernel)
theorem s49_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_13 :=
  LocalHeight.absolute pe context job49 s49_13 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(25403165585205781/1000000000000000000),(1490781351807968811/500000000000000000),(1763398311270619/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(341375408499969899/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_14 := job49.block.steps[14]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0144661962, Lean charge ≤ 0.0144661962. -/
def b049_7 : PairBlock :=
  ⟨.square (2063/6240) (329379884502070143/1000000000000000000) (300628576818987099/250000000000000000) (100031602664659041/100000000000000000),
   ⟨(151458333333/500000000000), (304166666667/1000000000000), (125000000000000001/125000000000000000), (21/50), (177227/1000000), (165806924458733469/125000000000000000), (231025180422177/500000000000000000), 4, 10137527813, (40839269906487631/250000000000000000), 20, [((151458333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (727/2400), 700, (14466196207187879/1000000000000000000)⟩

theorem b049_7_check : b049_7.check r 254 = true := by decide +kernel

def b049_7_w : Q5.RestrictedCheck.SlabWit := ⟨26, (874785905102960957019/10000000000000000000000), (21/50), (1000000000000000007903968753817/1000000000000000000000000000000), (83249550023717596331453084841/62500000000000000000000000000), (149992094134556182305053/250000000000000000000000000000)⟩
theorem b049_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((329379884502070143/1000000000000000000):ℚ):ℝ)*ℓ + (((300628576818987099/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2063/6240):ℚ)*ℓ)) (Real.exp (((727/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2063/6240) (727/2400) (130) b049_7_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2063/6240) (727/2400) (130) b049_7_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((329379884502070143/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2063/6240) (727/2400) (130) b049_7_w := by decide +kernel
  have ed : ((300628576818987099/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2063/6240) (727/2400) (130) b049_7_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_14 :=
  LocalHeight.absolute pe context job49 s49_14 b049_7 (2063/6240) (100031602664659041/100000000000000000) ⟨(329379884502070143/1000000000000000000),(300628576818987099/250000000000000000),(67417902094896503/500000000000000000),(590869313864058121/200000000000000000),(918977203183113/100000000000000000)⟩ ⟨(2063/6240),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_7_check rfl (b049_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_15 := job49.block.steps[15]'(by decide +kernel)
theorem s49_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_15 :=
  LocalHeight.absolute pe context job49 s49_15 b049_7 (2063/6240) (100031602664659041/100000000000000000) ⟨(329379884502070143/1000000000000000000),(300628576818987099/250000000000000000),(7526214297382893/50000000000000000),(590869313864058121/200000000000000000),(5129512451922809/500000000000000000)⟩ ⟨(2063/6240),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_7_check rfl (b049_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_16 := job49.block.steps[16]'(by decide +kernel)
theorem s49_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_16 :=
  LocalHeight.absolute pe context job49 s49_16 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(8326246611765647/250000000000000000),(1490781351807968811/500000000000000000),(2311914893466821/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(195439772426194901/500000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_17 := job49.block.steps[17]'(by decide +kernel)
theorem s49_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_17 :=
  LocalHeight.absolute pe context job49 s49_17 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(703175193496967/20000000000000000),(1490781351807968811/500000000000000000),(2440597303869241/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(200805262644762191/500000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_18 := job49.block.steps[18]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0135708313, Lean charge ≤ 0.0135708313. -/
def b049_8 : PairBlock :=
  ⟨.square (20591/62400) (82229468811289197/250000000000000000) (242281894704167651/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(152083333333/500000000000), (305416666667/1000000000000), (1000000000000000007/1000000000000000000), (21/50), (175977/1000000), (33153669501228369/25000000000000000), (48776832923877/100000000000000000), 4, 8617061756, (32671416265477143/200000000000000000), 20, [((152083333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (73/240), 700, (13570831257340251/1000000000000000000)⟩

theorem b049_8_check : b049_8.check r 254 = true := by decide +kernel

def b049_8_w : Q5.RestrictedCheck.SlabWit := ⟨26, (203670734860569388087/2500000000000000000000), (21/50), (1000000000000000006718500617383/1000000000000000000000000000000), (166499075340659167983500193651/125000000000000000000000000000), (308219780277338833268783/500000000000000000000000000000)⟩
theorem b049_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((82229468811289197/250000000000000000):ℚ):ℝ)*ℓ + (((242281894704167651/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20591/62400):ℚ)*ℓ)) (Real.exp (((73/240):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20591/62400) (73/240) (130) b049_8_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20591/62400) (73/240) (130) b049_8_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((82229468811289197/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20591/62400) (73/240) (130) b049_8_w := by decide +kernel
  have ed : ((242281894704167651/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20591/62400) (73/240) (130) b049_8_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_18 :=
  LocalHeight.absolute pe context job49 s49_18 b049_8 (20591/62400) (100031602664659041/100000000000000000) ⟨(82229468811289197/250000000000000000),(242281894704167651/200000000000000000),(67417902094896503/500000000000000000),(1478897634425432479/500000000000000000),(9211171619977337/1000000000000000000)⟩ ⟨(20591/62400),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_8_check rfl (b049_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_19 := job49.block.steps[19]'(by decide +kernel)
theorem s49_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_19 :=
  LocalHeight.absolute pe context job49 s49_19 b049_8 (20591/62400) (100031602664659041/100000000000000000) ⟨(82229468811289197/250000000000000000),(242281894704167651/200000000000000000),(7526214297382893/50000000000000000),(1478897634425432479/500000000000000000),(1028291438738923/100000000000000000)⟩ ⟨(20591/62400),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_8_check rfl (b049_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_20 := job49.block.steps[20]'(by decide +kernel)
theorem s49_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_20 :=
  LocalHeight.absolute pe context job49 s49_20 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(11523780476677051/250000000000000000),(1490781351807968811/500000000000000000),(799940265864351/250000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(91969916651516693/200000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_21 := job49.block.steps[21]'(by decide +kernel)
theorem s49_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_21 :=
  LocalHeight.absolute pe context job49 s49_21 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(12165200216165589/250000000000000000),(1490781351807968811/500000000000000000),(1688930731526513/500000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(118118506787039059/250000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_22 := job49.block.steps[22]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.01270307, Lean charge ≤ 0.01270307. -/
def b049_9 : PairBlock :=
  ⟨.square (2569/7800) (41055496474795839/125000000000000000) (1220284946076648951/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(152708333333/500000000000), (306666666667/1000000000000), (500000000000000003/500000000000000000), (21/50), (174727/1000000), (165727623339887859/125000000000000000), (257458886704047/500000000000000000), 4, 7324641143, (163357083329036291/1000000000000000000), 20, [((152708333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (733/2400), 700, (1270306996956611/100000000000000000)⟩

theorem b049_9_check : b049_9.check r 254 = true := by decide +kernel

def b049_9_w : Q5.RestrictedCheck.SlabWit := ⟨26, (188678247203987541957/2500000000000000000000), (21/50), (200000000000000001142166725393/200000000000000000000000000000), (332998099911195272969589133593/250000000000000000000000000000), (633362934909010136955469/1000000000000000000000000000000)⟩
theorem b049_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41055496474795839/125000000000000000):ℚ):ℝ)*ℓ + (((1220284946076648951/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((2569/7800):ℚ)*ℓ)) (Real.exp (((733/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (2569/7800) (733/2400) (130) b049_9_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (2569/7800) (733/2400) (130) b049_9_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41055496474795839/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (2569/7800) (733/2400) (130) b049_9_w := by decide +kernel
  have ed : ((1220284946076648951/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (2569/7800) (733/2400) (130) b049_9_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_22 :=
  LocalHeight.absolute pe context job49 s49_22 b049_9 (2569/7800) (100031602664659041/100000000000000000) ⟨(41055496474795839/125000000000000000),(1220284946076648951/1000000000000000000),(67417902094896503/500000000000000000),(740339410228324613/250000000000000000),(1154163056533131/125000000000000000)⟩ ⟨(2569/7800),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_9_check rfl (b049_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_23 := job49.block.steps[23]'(by decide +kernel)
theorem s49_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_23 :=
  LocalHeight.absolute pe context job49 s49_23 b049_9 (2569/7800) (100031602664659041/100000000000000000) ⟨(41055496474795839/125000000000000000),(1220284946076648951/1000000000000000000),(7526214297382893/50000000000000000),(740339410228324613/250000000000000000),(644226401866067/62500000000000000)⟩ ⟨(2569/7800),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_9_check rfl (b049_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_24 := job49.block.steps[24]'(by decide +kernel)
theorem s49_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_24 :=
  LocalHeight.absolute pe context job49 s49_24 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(12791623460162043/200000000000000000),(1490781351807968811/500000000000000000),(221987365436809/50000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(541671703382986731/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_25 := job49.block.steps[25]'(by decide +kernel)
theorem s49_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_25 :=
  LocalHeight.absolute pe context job49 s49_25 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(67576601082312661/1000000000000000000),(1490781351807968811/500000000000000000),(938185942458739/200000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(556783664981620151/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_26 := job49.block.steps[26]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0118653394, Lean charge ≤ 0.0118653394. -/
def b049_10 : PairBlock :=
  ⟨.square (20513/62400) (327958248943366973/1000000000000000000) (1229140949189887091/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(153333333333/500000000000), (307916666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (173477/1000000), (6627385297796763/5000000000000000), (10871567401079/20000000000000000), 4, 6226062827, (40839271420968689/250000000000000000), 20, [((153333333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (23/75), 700, (474613574335433/40000000000000000)⟩

theorem b049_10_check : b049_10.check r 254 = true := by decide +kernel

def b049_10_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10857414645590407943/156250000000000000000), (21/50), (1000000000000000004854300471521/1000000000000000000000000000000), (166499023873629341054912263851/125000000000000000000000000000), (325375456886315029245383/500000000000000000000000000000)⟩
theorem b049_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327958248943366973/1000000000000000000):ℚ):ℝ)*ℓ + (((1229140949189887091/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20513/62400):ℚ)*ℓ)) (Real.exp (((23/75):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20513/62400) (23/75) (130) b049_10_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20513/62400) (23/75) (130) b049_10_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327958248943366973/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20513/62400) (23/75) (130) b049_10_w := by decide +kernel
  have ed : ((1229140949189887091/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20513/62400) (23/75) (130) b049_10_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_26 :=
  LocalHeight.absolute pe context job49 s49_26 b049_10 (20513/62400) (100031602664659041/100000000000000000) ⟨(327958248943366973/1000000000000000000),(1229140949189887091/1000000000000000000),(67417902094896503/500000000000000000),(2965033805999680777/1000000000000000000),(2314043453094351/250000000000000000)⟩ ⟨(20513/62400),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_10_check rfl (b049_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_27 := job49.block.steps[27]'(by decide +kernel)
theorem s49_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_27 :=
  LocalHeight.absolute pe context job49 s49_27 b049_10 (20513/62400) (100031602664659041/100000000000000000) ⟨(327958248943366973/1000000000000000000),(1229140949189887091/1000000000000000000),(7526214297382893/50000000000000000),(2965033805999680777/1000000000000000000),(5166576348498499/500000000000000000)⟩ ⟨(20513/62400),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_10_check rfl (b049_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_28 := job49.block.steps[28]'(by decide +kernel)
theorem s49_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_28 :=
  LocalHeight.absolute pe context job49 s49_28 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(88981497241911983/1000000000000000000),(1490781351807968811/500000000000000000),(308839111890251/50000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(319453883576427477/500000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_29 := job49.block.steps[29]'(by decide +kernel)
theorem s49_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_29 :=
  LocalHeight.absolute pe context job49 s49_29 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(94015699595138293/1000000000000000000),(1490781351807968811/500000000000000000),(6526238839916207/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(20522890407999489/31250000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_30 := job49.block.steps[30]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0110602591, Lean charge ≤ 0.0110602591. -/
def b049_11 : PairBlock :=
  ⟨.square (10237/31200) (327460780555723453/1000000000000000000) (618988852362637077/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(153958333333/500000000000), (309166666667/1000000000000), (200000000000000001/200000000000000000), (21/50), (172227/1000000), (165639248653911783/125000000000000000), (286917115362739/500000000000000000), 4, 5292253581, (6534283538168821/40000000000000000), 20, [((153958333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (739/2400), 700, (11060259054578199/1000000000000000000)⟩

theorem b049_11_check : b049_11.check r 254 = true := by decide +kernel

def b049_11_w : Q5.RestrictedCheck.SlabWit := ⟨26, (158791521275080710771/2500000000000000000000), (21/50), (1000000000000000004126233507581/1000000000000000000000000000000), (33299799415124361476740272573/25000000000000000000000000000), (66861625212841086575809/100000000000000000000000000000)⟩
theorem b049_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((327460780555723453/1000000000000000000):ℚ):ℝ)*ℓ + (((618988852362637077/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10237/31200):ℚ)*ℓ)) (Real.exp (((739/2400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (10237/31200) (739/2400) (130) b049_11_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (10237/31200) (739/2400) (130) b049_11_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((327460780555723453/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (10237/31200) (739/2400) (130) b049_11_w := by decide +kernel
  have ed : ((618988852362637077/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (10237/31200) (739/2400) (130) b049_11_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_30 :=
  LocalHeight.absolute pe context job49 s49_30 b049_11 (10237/31200) (100031602664659041/100000000000000000) ⟨(327460780555723453/1000000000000000000),(618988852362637077/500000000000000000),(67417902094896503/500000000000000000),(37110298928841423/12500000000000000),(9279783254785829/1000000000000000000)⟩ ⟨(10237/31200),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b049_11_check rfl (b049_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_31 := job49.block.steps[31]'(by decide +kernel)
theorem s49_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_31 :=
  LocalHeight.absolute pe context job49 s49_31 b049_11 (10237/31200) (100031602664659041/100000000000000000) ⟨(327460780555723453/1000000000000000000),(618988852362637077/500000000000000000),(7526214297382893/50000000000000000),(37110298928841423/12500000000000000),(10359509156852039/1000000000000000000)⟩ ⟨(10237/31200),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_11_check rfl (b049_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_32 := job49.block.steps[32]'(by decide +kernel)
theorem s49_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_32 :=
  LocalHeight.absolute pe context job49 s49_32 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(123795183247398203/1000000000000000000),(1490781351807968811/500000000000000000),(429671287126971/50000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(376799390090743203/500000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_33 := job49.block.steps[33]'(by decide +kernel)
theorem s49_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_33 :=
  LocalHeight.absolute pe context job49 s49_33 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(26159799779207223/200000000000000000),(1490781351807968811/500000000000000000),(9079605964678801/1000000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(774623241595575671/1000000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_34 := job49.block.steps[34]'(by decide +kernel)
/-- plan block 49 (absolute), plan cells all; engine pair fee 0.0103919664, Lean charge ≤ 0.0103919664. -/
def b049_12 : PairBlock :=
  ⟨.square (157672741166666666666666940031/481245440000000000000000832000) (81773431032649369/250000000000000000) (1246114131356107053/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(154583333333/500000000000), (15505753329/50000000000), (250000000000000001/250000000000000000), (21/50), (21391/125000), (331194530080736781/250000000000000000), (601823306421073/1000000000000000000), 4, 4587678685, (32671418258197263/200000000000000000), 20, [((154583333333/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (371/1200), 700, (649497898151703/62500000000000000)⟩

theorem b049_12_check : b049_12.check r 254 = true := by decide +kernel

def b049_12_w : Q5.RestrictedCheck.SlabWit := ⟨26, (580189895020398341681/10000000000000000000000), (21/50), (1000000000000000003507364873471/1000000000000000000000000000000), (332997952507331860863443837181/250000000000000000000000000000), (682497556046378852054273/1000000000000000000000000000000)⟩
theorem b049_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81773431032649369/250000000000000000):ℚ):ℝ)*ℓ + (((1246114131356107053/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((157672741166666666666666940031/481245440000000000000000832000):ℚ)*ℓ)) (Real.exp (((371/1200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (157672741166666666666666940031/481245440000000000000000832000) (371/1200) (130) b049_12_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (157672741166666666666666940031/481245440000000000000000832000) (371/1200) (130) b049_12_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81773431032649369/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (157672741166666666666666940031/481245440000000000000000832000) (371/1200) (130) b049_12_w := by decide +kernel
  have ed : ((1246114131356107053/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (157672741166666666666666940031/481245440000000000000000832000) (371/1200) (130) b049_12_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s49_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_34 :=
  LocalHeight.absolute pe context job49 s49_34 b049_12 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(81773431032649369/250000000000000000),(1246114131356107053/1000000000000000000),(146017788300362491/1000000000000000000),(1485759302565746123/500000000000000000),(2516885809588519/250000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(818448196969190681/1000000000000000000),(1000000),(5)⟩
    b049_12_check rfl (b049_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s49_35 := job49.block.steps[35]'(by decide +kernel)
theorem s49_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job49 s49_35 :=
  LocalHeight.absolute pe context job49 s49_35 b049_4 (157672741166666666666666940031/481245440000000000000000832000) (100031602664659041/100000000000000000) ⟨(261061121407797/800000000000000),(23954525578302767/20000000000000000),(7526214297382893/50000000000000000),(1490781351807968811/500000000000000000),(5224432969879519/500000000000000000)⟩ ⟨(157672741166666666666666940031/481245440000000000000000832000),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b049_4_check rfl (b049_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid49 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job49.block.steps, PrimeHeightJob r job49 s := by
  intro s hs
  change s∈[s49_0,s49_1,s49_2,s49_3,s49_4,s49_5,s49_6,s49_7,s49_8,s49_9,s49_10,s49_11,s49_12,s49_13,s49_14,s49_15,s49_16,s49_17,s49_18,s49_19,s49_20,s49_21,s49_22,s49_23,s49_24,s49_25,s49_26,s49_27,s49_28,s49_29,s49_30,s49_31,s49_32,s49_33,s49_34,s49_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s49_0_paid pe
  · exact s49_1_paid pe
  · exact s49_2_paid pe
  · exact s49_3_paid pe
  · exact s49_4_paid pe
  · exact s49_5_paid pe
  · exact s49_6_paid pe
  · exact s49_7_paid pe
  · exact s49_8_paid pe
  · exact s49_9_paid pe
  · exact s49_10_paid pe
  · exact s49_11_paid pe
  · exact s49_12_paid pe
  · exact s49_13_paid pe
  · exact s49_14_paid pe
  · exact s49_15_paid pe
  · exact s49_16_paid pe
  · exact s49_17_paid pe
  · exact s49_18_paid pe
  · exact s49_19_paid pe
  · exact s49_20_paid pe
  · exact s49_21_paid pe
  · exact s49_22_paid pe
  · exact s49_23_paid pe
  · exact s49_24_paid pe
  · exact s49_25_paid pe
  · exact s49_26_paid pe
  · exact s49_27_paid pe
  · exact s49_28_paid pe
  · exact s49_29_paid pe
  · exact s49_30_paid pe
  · exact s49_31_paid pe
  · exact s49_32_paid pe
  · exact s49_33_paid pe
  · exact s49_34_paid pe
  · exact s49_35_paid pe
#print axioms paid49
def s50_0 := job50.block.steps[0]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00975331247, Lean charge ≤ 0.00975331247. -/
def b050_13 : PairBlock :=
  ⟨.square (6803/20800) (163306038321033871/500000000000000000) (62660635608916543/50000000000000000) (100031602664659041/100000000000000000),
   ⟨(310115066579/1000000000000), (249/800), (250000000000000001/250000000000000000), (21/50), (85043/500000), (66222227712201273/50000000000000000), (125924095932909/200000000000000000), 4, 4006484458, (81678547190978169/500000000000000000), 20, [((310115066579/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (74620730833333333333333461569/240622720000000000000000416000), 700, (9753312465142199/1000000000000000000)⟩

theorem b050_13_check : b050_13.check r 254 = true := by decide +kernel

def b050_13_w : Q5.RestrictedCheck.SlabWit := ⟨26, (266112862576866885427/5000000000000000000000), (21/50), (250000000000000000775132464299/250000000000000000000000000000), (166498950767442404230681598727/125000000000000000000000000000), (349744185865256439467091/500000000000000000000000000000)⟩
theorem b050_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((163306038321033871/500000000000000000):ℚ):ℝ)*ℓ + (((62660635608916543/50000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((6803/20800):ℚ)*ℓ)) (Real.exp (((74620730833333333333333461569/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (6803/20800) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_13_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (6803/20800) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_13_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((163306038321033871/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (6803/20800) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_13_w := by decide +kernel
  have ed : ((62660635608916543/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (6803/20800) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_13_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_0 :=
  LocalHeight.absolute pe context job50 s50_0 b050_13 (6803/20800) (100031602664659041/100000000000000000) ⟨(163306038321033871/500000000000000000),(62660635608916543/50000000000000000),(60391231810361199/500000000000000000),(2975301765379131437/1000000000000000000),(1043599949670773/125000000000000000)⟩ ⟨(6803/20800),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b050_13_check rfl (b050_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_1 := job50.block.steps[1]'(by decide +kernel)
theorem s50_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_1 :=
  LocalHeight.absolute pe context job50 s50_1 b050_13 (6803/20800) (100031602664659041/100000000000000000) ⟨(163306038321033871/500000000000000000),(62660635608916543/50000000000000000),(127615832146033207/1000000000000000000),(2975301765379131437/1000000000000000000),(8821139891499591/1000000000000000000)⟩ ⟨(6803/20800),0,(765139445123245243/1000000000000000000),(1000000),(5)⟩
    b050_13_check rfl (b050_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_2 := job50.block.steps[2]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00624780859, Lean charge ≤ 0.00624780859. -/
def b050_14 : PairBlock :=
  ⟨.square (25841947833333333333333378151/80207573333333333333333472000) (321956273644790479/1000000000000000000) (51018181111092443/40000000000000000) (100031602664659041/100000000000000000),
   ⟨(310115066579/1000000000000), (321007862433/1000000000000), (250000000000000001/250000000000000000), (21/50), (165207/1000000), (330666434004787383/250000000000000000), (777855331737539/1000000000000000000), 4, 2124728783, (163357115990536833/1000000000000000000), 20, [((310115066579/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (74620730833333333333333461569/240622720000000000000000416000), 700, (6247808592142041/1000000000000000000)⟩

theorem b050_14_check : b050_14.check r 254 = true := by decide +kernel

def b050_14_w : Q5.RestrictedCheck.SlabWit := ⟨26, (76385966951466237781/2000000000000000000000), (21/50), (250000000000000000775132464299/250000000000000000000000000000), (332997407489962966748321503701/250000000000000000000000000000), (864170012344417226165433/1000000000000000000000000000000)⟩
theorem b050_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321956273644790479/1000000000000000000):ℚ):ℝ)*ℓ + (((51018181111092443/40000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((25841947833333333333333378151/80207573333333333333333472000):ℚ)*ℓ)) (Real.exp (((74620730833333333333333461569/240622720000000000000000416000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (25841947833333333333333378151/80207573333333333333333472000) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_14_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (25841947833333333333333378151/80207573333333333333333472000) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_14_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321956273644790479/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (25841947833333333333333378151/80207573333333333333333472000) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_14_w := by decide +kernel
  have ed : ((51018181111092443/40000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (25841947833333333333333378151/80207573333333333333333472000) (74620730833333333333333461569/240622720000000000000000416000) (130) b050_14_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_2 :=
  LocalHeight.absolute pe context job50 s50_2 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(10514411855096311/1000000000000000000),(30155637277753619/10000000000000000),(746565228091479/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(219624510009699429/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_3 := job50.block.steps[3]'(by decide +kernel)
theorem s50_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_3 :=
  LocalHeight.absolute pe context job50 s50_3 b050_13 (6803/20800) (100031602664659041/100000000000000000) ⟨(163306038321033871/500000000000000000),(62660635608916543/50000000000000000),(7526214297382893/50000000000000000),(2975301765379131437/1000000000000000000),(416185283936543/40000000000000000)⟩ ⟨(6803/20800),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_13_check rfl (b050_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_4 := job50.block.steps[4]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00905172388, Lean charge ≤ 0.00905172388. -/
def b050_15 : PairBlock :=
  ⟨.square (679/2080) (81519331961050093/250000000000000000) (252289989815982777/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(249/800), (5/16), (1000000000000000003/1000000000000000000), (21/50), (84447/500000), (827527522039173/625000000000000), (1657492653609/2500000000000000), 4, 3431351349, (163357098471451301/1000000000000000000), 20, [((249/1600), (-346573590279972143/500000000000000000))]⟩,
   (249/800), 700, (4525861937516437/500000000000000000)⟩

theorem b050_15_check : b050_15.check r 254 = true := by decide +kernel

def b050_15_w : Q5.RestrictedCheck.SlabWit := ⟨26, (476567860665521508987/10000000000000000000000), (21/50), (1000000000000000002675220144291/1000000000000000000000000000000), (332997843924839985999264791961/250000000000000000000000000000), (718691720004666911736013/1000000000000000000000000000000)⟩
theorem b050_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81519331961050093/250000000000000000):ℚ):ℝ)*ℓ + (((252289989815982777/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((679/2080):ℚ)*ℓ)) (Real.exp (((249/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (679/2080) (249/800) (130) b050_15_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (679/2080) (249/800) (130) b050_15_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81519331961050093/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (679/2080) (249/800) (130) b050_15_w := by decide +kernel
  have ed : ((252289989815982777/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (679/2080) (249/800) (130) b050_15_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_4 :=
  LocalHeight.absolute pe context job50 s50_4 b050_15 (679/2080) (100031602664659041/100000000000000000) ⟨(81519331961050093/250000000000000000),(252289989815982777/200000000000000000),(60391231810361199/500000000000000000),(2979489386532172571/1000000000000000000),(167445139093511/20000000000000000)⟩ ⟨(679/2080),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b050_15_check rfl (b050_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_5 := job50.block.steps[5]'(by decide +kernel)
theorem s50_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_5 :=
  LocalHeight.absolute pe context job50 s50_5 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(861561778487449/62500000000000000),(30155637277753619/10000000000000000),(244697306719869/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(251473089078787613/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_6 := job50.block.steps[6]'(by decide +kernel)
theorem s50_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_6 :=
  LocalHeight.absolute pe context job50 s50_6 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(14552268231916617/1000000000000000000),(30155637277753619/10000000000000000),(129158644362777/125000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(258376885491028479/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_7 := job50.block.steps[7]'(by decide +kernel)
theorem s50_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_7 :=
  LocalHeight.absolute pe context job50 s50_7 b050_15 (679/2080) (100031602664659041/100000000000000000) ⟨(81519331961050093/250000000000000000),(252289989815982777/200000000000000000),(7526214297382893/50000000000000000),(2979489386532172571/1000000000000000000),(10433865663066629/1000000000000000000)⟩ ⟨(679/2080),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_15_check rfl (b050_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_8 := job50.block.steps[8]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00834770157, Lean charge ≤ 0.00834770157. -/
def b050_16 : PairBlock :=
  ⟨.square (6777/20800) (162768705142283501/500000000000000000) (254043598189485599/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(5/16), (251/800), (1000000000000000003/1000000000000000000), (21/50), (41911/250000), (330900300510362577/250000000000000000), (699899829879141/1000000000000000000), 4, 2916703858, (81678551749071781/500000000000000000), 20, [((5/32), (-346573590279972143/500000000000000000))]⟩,
   (5/16), 700, (8347701568406571/1000000000000000000)⟩

theorem b050_16_check : b050_16.check r 254 = true := by decide +kernel

def b050_16_w : Q5.RestrictedCheck.SlabWit := ⟨26, (417323492523844817141/10000000000000000000000), (21/50), (1000000000000000002273980167543/1000000000000000000000000000000), (166498892366601194347304437683/125000000000000000000000000000), (369211132935217565187439/500000000000000000000000000000)⟩
theorem b050_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((162768705142283501/500000000000000000):ℚ):ℝ)*ℓ + (((254043598189485599/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((6777/20800):ℚ)*ℓ)) (Real.exp (((5/16):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (6777/20800) (5/16) (130) b050_16_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (6777/20800) (5/16) (130) b050_16_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((162768705142283501/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (6777/20800) (5/16) (130) b050_16_w := by decide +kernel
  have ed : ((254043598189485599/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (6777/20800) (5/16) (130) b050_16_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_8 :=
  LocalHeight.absolute pe context job50 s50_8 b050_16 (6777/20800) (100031602664659041/100000000000000000) ⟨(162768705142283501/500000000000000000),(254043598189485599/200000000000000000),(60391231810361199/500000000000000000),(1491849524727154637/500000000000000000),(839586767942029/100000000000000000)⟩ ⟨(6777/20800),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b050_16_check rfl (b050_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_9 := job50.block.steps[9]'(by decide +kernel)
theorem s50_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_9 :=
  LocalHeight.absolute pe context job50 s50_9 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(3815769295463389/200000000000000000),(30155637277753619/10000000000000000),(1354674285957001/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(147922546390918717/500000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_10 := job50.block.steps[10]'(by decide +kernel)
theorem s50_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_10 :=
  LocalHeight.absolute pe context job50 s50_10 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(20140785201504723/1000000000000000000),(30155637277753619/10000000000000000),(1430076175931299/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(303967052461930303/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_11 := job50.block.steps[11]'(by decide +kernel)
theorem s50_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_11 :=
  LocalHeight.absolute pe context job50 s50_11 b050_16 (6777/20800) (100031602664659041/100000000000000000) ⟨(162768705142283501/500000000000000000),(254043598189485599/200000000000000000),(7526214297382893/50000000000000000),(1491849524727154637/500000000000000000),(5231645180397421/500000000000000000)⟩ ⟨(6777/20800),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_16_check rfl (b050_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_12 := job50.block.steps[12]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00767919759, Lean charge ≤ 0.00767919759. -/
def b050_17 : PairBlock :=
  ⟨.square (1691/5200) (81246520093226923/250000000000000000) (255793558060565429/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(251/800), (63/200), (500000000000000001/500000000000000000), (21/50), (83197/500000), (66156686024401161/50000000000000000), (147771325199613/200000000000000000), 4, 2479245210, (163357109411787281/1000000000000000000), 20, [((251/1600), (-346573590279972143/500000000000000000))]⟩,
   (251/800), 700, (7679197585131083/1000000000000000000)⟩

theorem b050_17_check : b050_17.check r 254 = true := by decide +kernel

def b050_17_w : Q5.RestrictedCheck.SlabWit := ⟨26, (358202328652049854721/10000000000000000000000), (21/50), (200000000000000000386583946253/200000000000000000000000000000), (41624715489568985666677783131/31250000000000000000000000000), (94836810338111107405623/125000000000000000000000000000)⟩
theorem b050_17_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((81246520093226923/250000000000000000):ℚ):ℝ)*ℓ + (((255793558060565429/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1691/5200):ℚ)*ℓ)) (Real.exp (((251/800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1691/5200) (251/800) (130) b050_17_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1691/5200) (251/800) (130) b050_17_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((81246520093226923/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1691/5200) (251/800) (130) b050_17_w := by decide +kernel
  have ed : ((255793558060565429/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1691/5200) (251/800) (130) b050_17_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_12 :=
  LocalHeight.absolute pe context job50 s50_12 b050_17 (1691/5200) (100031602664659041/100000000000000000) ⟨(81246520093226923/250000000000000000),(255793558060565429/200000000000000000),(60391231810361199/500000000000000000),(1494011873520936287/500000000000000000),(421007972297489/50000000000000000)⟩ ⟨(1691/5200),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b050_17_check rfl (b050_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_13 := job50.block.steps[13]'(by decide +kernel)
theorem s50_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_13 :=
  LocalHeight.absolute pe context job50 s50_13 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(5281141642913711/200000000000000000),(30155637277753619/10000000000000000),(1874910727086581/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(174023230962244731/500000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_14 := job50.block.steps[14]'(by decide +kernel)
theorem s50_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_14 :=
  LocalHeight.absolute pe context job50 s50_14 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(27875463952998139/1000000000000000000),(30155637277753619/10000000000000000),(989634626787939/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(178800763866321391/500000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_15 := job50.block.steps[15]'(by decide +kernel)
theorem s50_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_15 :=
  LocalHeight.absolute pe context job50 s50_15 b050_17 (1691/5200) (100031602664659041/100000000000000000) ⟨(81246520093226923/250000000000000000),(255793558060565429/200000000000000000),(7526214297382893/50000000000000000),(1494011873520936287/500000000000000000),(2623390950500461/250000000000000000)⟩ ⟨(1691/5200),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_17_check rfl (b050_17_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_16 := job50.block.steps[16]'(by decide +kernel)
/-- plan block 50 (absolute), plan cells all; engine pair fee 0.00703550483, Lean charge ≤ 0.00703550483. -/
def b050_18 : PairBlock :=
  ⟨.square (6751/20800) (16221170355477347/50000000000000000) (257539911253795217/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(63/200), (253/800), (500000000000000001/500000000000000000), (21/50), (20643/125000), (165330027332892381/125000000000000000), (389990889035873/500000000000000000), 4, 2107398320, (81678558184441793/500000000000000000), 20, [((63/400), (-346573590279972143/500000000000000000))]⟩,
   (63/200), 700, (3517752412678771/500000000000000000)⟩

theorem b050_18_check : b050_18.check r 254 = true := by decide +kernel

def b050_18_w : Q5.RestrictedCheck.SlabWit := ⟨26, (299202955089773777341/10000000000000000000000), (21/50), (1000000000000000001643012872689/1000000000000000000000000000000), (332997661430276313589408111737/250000000000000000000000000000), (779523241228803530629421/1000000000000000000000000000000)⟩
theorem b050_18_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((16221170355477347/50000000000000000):ℚ):ℝ)*ℓ + (((257539911253795217/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((6751/20800):ℚ)*ℓ)) (Real.exp (((63/200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (6751/20800) (63/200) (130) b050_18_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (6751/20800) (63/200) (130) b050_18_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((16221170355477347/50000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (6751/20800) (63/200) (130) b050_18_w := by decide +kernel
  have ed : ((257539911253795217/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (6751/20800) (63/200) (130) b050_18_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s50_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_16 :=
  LocalHeight.absolute pe context job50 s50_16 b050_18 (6751/20800) (100031602664659041/100000000000000000) ⟨(16221170355477347/50000000000000000),(257539911253795217/200000000000000000),(60391231810361199/500000000000000000),(1496231898311228873/500000000000000000),(337805473359327/40000000000000000)⟩ ⟨(6751/20800),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b050_18_check rfl (b050_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_17 := job50.block.steps[17]'(by decide +kernel)
theorem s50_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_17 :=
  LocalHeight.absolute pe context job50 s50_17 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(36546309397788551/1000000000000000000),(30155637277753619/10000000000000000),(2594933904765881/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(2047293374365409/5000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_18 := job50.block.steps[18]'(by decide +kernel)
theorem s50_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_18 :=
  LocalHeight.absolute pe context job50 s50_18 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(7716099276376233/200000000000000000),(30155637277753619/10000000000000000),(2739369303596461/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(420699715975750351/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_19 := job50.block.steps[19]'(by decide +kernel)
theorem s50_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_19 :=
  LocalHeight.absolute pe context job50 s50_19 b050_18 (6751/20800) (100031602664659041/100000000000000000) ⟨(16221170355477347/50000000000000000),(257539911253795217/200000000000000000),(7526214297382893/50000000000000000),(1496231898311228873/500000000000000000),(2104938338826009/200000000000000000)⟩ ⟨(6751/20800),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_18_check rfl (b050_18_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_20 := job50.block.steps[20]'(by decide +kernel)
theorem s50_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_20 :=
  LocalHeight.absolute pe context job50 s50_20 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(11978569512340207/250000000000000000),(30155637277753619/10000000000000000),(3402105073848841/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(234417911315757507/500000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_21 := job50.block.steps[21]'(by decide +kernel)
theorem s50_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_21 :=
  LocalHeight.absolute pe context job50 s50_21 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(25290606102016847/500000000000000000),(30155637277753619/10000000000000000),(897867012122619/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(9634139390573323/20000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_22 := job50.block.steps[22]'(by decide +kernel)
theorem s50_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_22 :=
  LocalHeight.absolute pe context job50 s50_22 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(53396589329673031/1000000000000000000),(30155637277753619/10000000000000000),(3791371066836451/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(494931473431513181/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_23 := job50.block.steps[23]'(by decide +kernel)
theorem s50_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_23 :=
  LocalHeight.absolute pe context job50 s50_23 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(59589983585872977/1000000000000000000),(30155637277753619/10000000000000000),(21155633953121/5000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(522847392153464241/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_24 := job50.block.steps[24]'(by decide +kernel)
theorem s50_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_24 :=
  LocalHeight.absolute pe context job50 s50_24 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(33261713321598547/500000000000000000),(30155637277753619/10000000000000000),(4723428934470841/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(552427919044367473/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_25 := job50.block.steps[25]'(by decide +kernel)
theorem s50_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_25 :=
  LocalHeight.absolute pe context job50 s50_25 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(137279384645261/1953125000000000),(30155637277753619/10000000000000000),(4990660862391359/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(113567993115644627/200000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_26 := job50.block.steps[26]'(by decide +kernel)
theorem s50_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_26 :=
  LocalHeight.absolute pe context job50 s50_26 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(14852718614951753/200000000000000000),(30155637277753619/10000000000000000),(5273011659313791/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(72960248611634059/125000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_27 := job50.block.steps[27]'(by decide +kernel)
theorem s50_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_27 :=
  LocalHeight.absolute pe context job50 s50_27 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(5181521697192733/62500000000000000),(30155637277753619/10000000000000000),(1471634925866313/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(616704283786951699/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_28 := job50.block.steps[28]'(by decide +kernel)
theorem s50_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_28 :=
  LocalHeight.absolute pe context job50 s50_28 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(46275237250449761/500000000000000000),(30155637277753619/10000000000000000),(6571453264145099/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(651594842531367679/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_29 := job50.block.steps[29]'(by decide +kernel)
theorem s50_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_29 :=
  LocalHeight.absolute pe context job50 s50_29 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(6111662169782561/62500000000000000),(30155637277753619/10000000000000000),(1388647741688823/200000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(167443380483926713/250000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_30 := job50.block.steps[30]'(by decide +kernel)
theorem s50_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_30 :=
  LocalHeight.absolute pe context job50 s50_30 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(2066379055930219/20000000000000000),(30155637277753619/10000000000000000),(7336058224056823/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(137691872742091391/200000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_31 := job50.block.steps[31]'(by decide +kernel)
theorem s50_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_31 :=
  LocalHeight.absolute pe context job50 s50_31 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(57670185185619479/500000000000000000),(30155637277753619/10000000000000000),(2047406719012597/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(727409525893830423/1000000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_32 := job50.block.steps[32]'(by decide +kernel)
theorem s50_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_32 :=
  LocalHeight.absolute pe context job50 s50_32 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(32190127457969719/250000000000000000),(30155637277753619/10000000000000000),(57140689795941/6250000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(192140831489808641/250000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_33 := job50.block.steps[33]'(by decide +kernel)
theorem s50_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_33 :=
  LocalHeight.absolute pe context job50 s50_33 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(136045242969555801/1000000000000000000),(30155637277753619/10000000000000000),(9659755509681491/1000000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(9875065993051437/12500000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_34 := job50.block.steps[34]'(by decide +kernel)
theorem s50_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_34 :=
  LocalHeight.absolute pe context job50 s50_34 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(143742115954740767/1000000000000000000),(30155637277753619/10000000000000000),(2551566056737839/250000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(203011359139024789/250000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s50_35 := job50.block.steps[35]'(by decide +kernel)
theorem s50_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job50 s50_35 :=
  LocalHeight.absolute pe context job50 s50_35 b050_14 (25841947833333333333333378151/80207573333333333333333472000) (100031602664659041/100000000000000000) ⟨(321956273644790479/1000000000000000000),(51018181111092443/40000000000000000),(7526214297382893/50000000000000000),(30155637277753619/10000000000000000),(5343912689579093/500000000000000000)⟩ ⟨(25841947833333333333333378151/80207573333333333333333472000),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b050_14_check rfl (b050_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid50 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job50.block.steps, PrimeHeightJob r job50 s := by
  intro s hs
  change s∈[s50_0,s50_1,s50_2,s50_3,s50_4,s50_5,s50_6,s50_7,s50_8,s50_9,s50_10,s50_11,s50_12,s50_13,s50_14,s50_15,s50_16,s50_17,s50_18,s50_19,s50_20,s50_21,s50_22,s50_23,s50_24,s50_25,s50_26,s50_27,s50_28,s50_29,s50_30,s50_31,s50_32,s50_33,s50_34,s50_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s50_0_paid pe
  · exact s50_1_paid pe
  · exact s50_2_paid pe
  · exact s50_3_paid pe
  · exact s50_4_paid pe
  · exact s50_5_paid pe
  · exact s50_6_paid pe
  · exact s50_7_paid pe
  · exact s50_8_paid pe
  · exact s50_9_paid pe
  · exact s50_10_paid pe
  · exact s50_11_paid pe
  · exact s50_12_paid pe
  · exact s50_13_paid pe
  · exact s50_14_paid pe
  · exact s50_15_paid pe
  · exact s50_16_paid pe
  · exact s50_17_paid pe
  · exact s50_18_paid pe
  · exact s50_19_paid pe
  · exact s50_20_paid pe
  · exact s50_21_paid pe
  · exact s50_22_paid pe
  · exact s50_23_paid pe
  · exact s50_24_paid pe
  · exact s50_25_paid pe
  · exact s50_26_paid pe
  · exact s50_27_paid pe
  · exact s50_28_paid pe
  · exact s50_29_paid pe
  · exact s50_30_paid pe
  · exact s50_31_paid pe
  · exact s50_32_paid pe
  · exact s50_33_paid pe
  · exact s50_34_paid pe
  · exact s50_35_paid pe
#print axioms paid50
def s51_0 := job51.block.steps[0]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.00437707039, Lean charge ≤ 0.00437707039. -/
def b051_19 : PairBlock :=
  ⟨.square (20071/62400) (321649994197597987/1000000000000000000) (132902027807418667/100000000000000000) (100031602664659041/100000000000000000),
   ⟨(10031495701/31250000000), (161041666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (159223/1000000), (164987812839105789/125000000000000000), (504062386964737/500000000000000000), 4, 976016451, (32671434027663089/200000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (12873630833333333333333355449/40103786666666666666666736000), 700, (4377070387470367/1000000000000000000)⟩

theorem b051_19_check : b051_19.check r 254 = true := by decide +kernel

def b051_19_w : Q5.RestrictedCheck.SlabWit := ⟨26, (10001871967473778263/5000000000000000000000), (21/50), (1000000000000000000752397546553/1000000000000000000000000000000), (83249336592574165837944866619/62500000000000000000000000000), (221135808611387351711127/250000000000000000000000000000)⟩
theorem b051_19_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321649994197597987/1000000000000000000):ℚ):ℝ)*ℓ + (((132902027807418667/100000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20071/62400):ℚ)*ℓ)) (Real.exp (((12873630833333333333333355449/40103786666666666666666736000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (130) b051_19_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (130) b051_19_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321649994197597987/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (130) b051_19_w := by decide +kernel
  have ed : ((132902027807418667/100000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (20071/62400) (12873630833333333333333355449/40103786666666666666666736000) (130) b051_19_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s51_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_0 :=
  LocalHeight.absolute pe context job51 s51_0 b051_19 (20071/62400) (100031602664659041/100000000000000000) ⟨(321649994197597987/1000000000000000000),(132902027807418667/100000000000000000),(60391231810361199/500000000000000000),(602932244038559503/200000000000000000),(1071321487389713/125000000000000000)⟩ ⟨(20071/62400),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b051_19_check rfl (b051_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_1 := job51.block.steps[1]'(by decide +kernel)
theorem s51_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_1 :=
  LocalHeight.absolute pe context job51 s51_1 b051_19 (20071/62400) (100031602664659041/100000000000000000) ⟨(321649994197597987/1000000000000000000),(132902027807418667/100000000000000000),(67417902094896503/500000000000000000),(602932244038559503/200000000000000000),(478388964648387/50000000000000000)⟩ ⟨(20071/62400),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b051_19_check rfl (b051_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_2 := job51.block.steps[2]'(by decide +kernel)
theorem s51_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_2 :=
  LocalHeight.absolute pe context job51 s51_2 b051_19 (20071/62400) (100031602664659041/100000000000000000) ⟨(321649994197597987/1000000000000000000),(132902027807418667/100000000000000000),(14246425216820817/100000000000000000),(602932244038559503/200000000000000000),(10109084379134811/1000000000000000000)⟩ ⟨(20071/62400),0,(808427846808752191/1000000000000000000),(1000000),(5)⟩
    b051_19_check rfl (b051_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_3 := job51.block.steps[3]'(by decide +kernel)
theorem s51_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_3 :=
  LocalHeight.absolute pe context job51 s51_3 b051_19 (20071/62400) (100031602664659041/100000000000000000) ⟨(321649994197597987/1000000000000000000),(132902027807418667/100000000000000000),(7526214297382893/50000000000000000),(602932244038559503/200000000000000000),(10681014251612087/1000000000000000000)⟩ ⟨(20071/62400),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b051_19_check rfl (b051_19_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_4 := job51.block.steps[4]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.00399342519, Lean charge ≤ 0.00399342519. -/
def b051_20 : PairBlock :=
  ⟨.square (313/975) (12841025641025641/40000000000000000) (266397818815268047/200000000000000000) (100031602664659041/100000000000000000),
   ⟨(322083333333/1000000000000), (161666666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (158589/1000000), (41236423016869947/31250000000000000), (129525661043351/125000000000000000), 4, 898799012, (10209823671426037/62500000000000000), 20, [((322083333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (313/975), 700, (3993425185039333/1000000000000000000)⟩

theorem b051_20_check : b051_20.check r 254 = true := by decide +kernel

theorem b051_20_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12841025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((266397818815268047/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((313/975):ℚ)*ℓ)) (Real.exp (((313/975):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (313/975) (130) (332997273519085058870450959497/250000000000000000000000000000) (908826971647043183013501/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (313/975) (130) (332997273519085058870450959497/250000000000000000000000000000) (908826971647043183013501/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s51_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_4 :=
  LocalHeight.absolute pe context job51 s51_4 b051_20 (313/975) (100031602664659041/100000000000000000) ⟨(12841025641025641/40000000000000000),(266397818815268047/200000000000000000),(60391231810361199/500000000000000000),(120805644794262613/40000000000000000),(8601724681014357/1000000000000000000)⟩ ⟨(313/975),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b051_20_check rfl (b051_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_5 := job51.block.steps[5]'(by decide +kernel)
theorem s51_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_5 :=
  LocalHeight.absolute pe context job51 s51_5 b051_20 (313/975) (100031602664659041/100000000000000000) ⟨(12841025641025641/40000000000000000),(266397818815268047/200000000000000000),(67417902094896503/500000000000000000),(120805644794262613/40000000000000000),(4801278389327263/500000000000000000)⟩ ⟨(313/975),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b051_20_check rfl (b051_20_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_6 := job51.block.steps[6]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.00188623378, Lean charge ≤ 0.00188623378. -/
def b051_21 : PairBlock :=
  ⟨.square (11725433294871794871794892137/37018880000000000000000064000) (316741978549102373/1000000000000000000) (33299671739567291/25000000000000000) (100031602664659041/100000000000000000),
   ⟨(10031495701/31250000000), (331900658287/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (156447/1000000), (329589027068859531/250000000000000000), (1136990977046823/1000000000000000000), 4, 680344605, (163357213664834043/1000000000000000000), 20, [((10031495701/62500000000), (-346573590279972143/500000000000000000))]⟩,
   (11725433294871794871794892137/37018880000000000000000064000), 700, (1886233782668329/1000000000000000000)⟩

theorem b051_21_check : b051_21.check r 254 = true := by decide +kernel

theorem b051_21_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((316741978549102373/1000000000000000000):ℚ):ℝ)*ℓ + (((33299671739567291/25000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((11725433294871794871794892137/37018880000000000000000064000):ℚ)*ℓ)) (Real.exp (((11725433294871794871794892137/37018880000000000000000064000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (11725433294871794871794892137/37018880000000000000000064000) (130) (332996717395672910209409830299/250000000000000000000000000000) (1094201442363263530056567/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (11725433294871794871794892137/37018880000000000000000064000) (130) (332996717395672910209409830299/250000000000000000000000000000) (1094201442363263530056567/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s51_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_6 :=
  LocalHeight.absolute pe context job51 s51_6 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(15126577335539297/1000000000000000000),(191232859940037737/62500000000000000),(552837276450573/500000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(8232062726904557/31250000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_7 := job51.block.steps[7]'(by decide +kernel)
theorem s51_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_7 :=
  LocalHeight.absolute pe context job51 s51_7 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(15968530660973747/1000000000000000000),(191232859940037737/62500000000000000),(1167216985535671/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(270657952160025131/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_8 := job51.block.steps[8]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.00366454082, Lean charge ≤ 0.00366454082. -/
def b051_22 : PairBlock :=
  ⟨.square (19993/62400) (12816025641025641/40000000000000000) (1331988794671434087/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(323333333333/1000000000000), (162291666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (158277/1000000), (65969814050231079/50000000000000000), (210061983256307/200000000000000000), 4, 863073143, (1633571832447871/10000000000000000), 20, [((323333333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (19993/62400), 700, (732908163975211/200000000000000000)⟩

theorem b051_22_check : b051_22.check r 254 = true := by decide +kernel

theorem b051_22_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12816025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((1331988794671434087/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((19993/62400):ℚ)*ℓ)) (Real.exp (((19993/62400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (19993/62400) (130) (332997198667858521797897861157/250000000000000000000000000000) (933777380492734034046281/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (19993/62400) (130) (332997198667858521797897861157/250000000000000000000000000000) (933777380492734034046281/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s51_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_8 :=
  LocalHeight.absolute pe context job51 s51_8 b051_22 (19993/62400) (100031602664659041/100000000000000000) ⟨(12816025641025641/40000000000000000),(1331988794671434087/1000000000000000000),(60391231810361199/500000000000000000),(1512926352215843327/500000000000000000),(431713704900451/50000000000000000)⟩ ⟨(19993/62400),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b051_22_check rfl (b051_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_9 := job51.block.steps[9]'(by decide +kernel)
theorem s51_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_9 :=
  LocalHeight.absolute pe context job51 s51_9 b051_22 (19993/62400) (100031602664659041/100000000000000000) ⟨(12816025641025641/40000000000000000),(1331988794671434087/1000000000000000000),(67417902094896503/500000000000000000),(1512926352215843327/500000000000000000),(481944670070633/50000000000000000)⟩ ⟨(19993/62400),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b051_22_check rfl (b051_22_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_10 := job51.block.steps[10]'(by decide +kernel)
theorem s51_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_10 :=
  LocalHeight.absolute pe context job51 s51_10 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(20935646601184247/1000000000000000000),(191232859940037737/62500000000000000),(1530287465696251/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(309907083277792239/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_11 := job51.block.steps[11]'(by decide +kernel)
theorem s51_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_11 :=
  LocalHeight.absolute pe context job51 s51_11 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(22100935806070931/1000000000000000000),(191232859940037737/62500000000000000),(20193300981133/12500000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(159207546346713837/500000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_12 := job51.block.steps[12]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.0033329739, Lean charge ≤ 0.0033329739. -/
def b051_23 : PairBlock :=
  ⟨.square (9977/31200) (12791025641025641/40000000000000000) (665994243523419603/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(324583333333/1000000000000), (162916666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (39491/250000), (164903020998510303/125000000000000000), (532326333829899/500000000000000000), 4, 828659588, (20419648493555741/125000000000000000), 20, [((324583333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (9977/31200), 700, (3332973897052573/1000000000000000000)⟩

theorem b051_23_check : b051_23.check r 254 = true := by decide +kernel

theorem b051_23_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12791025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665994243523419603/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9977/31200):ℚ)*ℓ)) (Real.exp (((9977/31200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9977/31200) (130) (166498560880854900777307028199/125000000000000000000000000000) (479706381699740897657267/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9977/31200) (130) (166498560880854900777307028199/125000000000000000000000000000) (479706381699740897657267/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s51_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_12 :=
  LocalHeight.absolute pe context job51 s51_12 b051_23 (9977/31200) (100031602664659041/100000000000000000) ⟨(12791025641025641/40000000000000000),(665994243523419603/500000000000000000),(60391231810361199/500000000000000000),(606317186721315233/200000000000000000),(4333504310883523/500000000000000000)⟩ ⟨(9977/31200),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b051_23_check rfl (b051_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_13 := job51.block.steps[13]'(by decide +kernel)
theorem s51_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_13 :=
  LocalHeight.absolute pe context job51 s51_13 b051_23 (9977/31200) (100031602664659041/100000000000000000) ⟨(12791025641025641/40000000000000000),(665994243523419603/500000000000000000),(67417902094896503/500000000000000000),(606317186721315233/200000000000000000),(1935087333713453/200000000000000000)⟩ ⟨(9977/31200),0,(6291887012994069/8000000000000000),(1000000),(5)⟩
    b051_23_check rfl (b051_23_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_14 := job51.block.steps[14]'(by decide +kernel)
theorem s51_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_14 :=
  LocalHeight.absolute pe context job51 s51_14 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(5795115297892351/200000000000000000),(191232859940037737/62500000000000000),(2117964749683829/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(569671354683589/1562500000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_15 := job51.block.steps[15]'(by decide +kernel)
theorem s51_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_15 :=
  LocalHeight.absolute pe context job51 s51_15 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(30588372460455469/1000000000000000000),(191232859940037737/62500000000000000),(22358517921121/10000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(374598900367866893/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_16 := job51.block.steps[16]'(by decide +kernel)
/-- plan block 51 (absolute), plan cells all; engine pair fee 0.00300163462, Lean charge ≤ 0.00300163462. -/
def b051_24 : PairBlock :=
  ⟨.square (3983/12480) (12766025641025641/40000000000000000) (665994085488448511/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(325833333333/1000000000000), (163541666667/500000000000), (1000000000000000001/1000000000000000000), (21/50), (39413/250000), (65952513290475843/50000000000000000), (215828903174719/200000000000000000), 4, 795721652, (10209824551967031/62500000000000000), 20, [((325833333333/2000000000000), (-346573590279972143/500000000000000000))]⟩,
   (3983/12480), 700, (1500817311851541/500000000000000000)⟩

theorem b051_24_check : b051_24.check r 254 = true := by decide +kernel

theorem b051_24_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((12766025641025641/40000000000000000):ℚ):ℝ)*ℓ + (((665994085488448511/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((3983/12480):ℚ)*ℓ)) (Real.exp (((3983/12480):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (3983/12480) (130) (332997042744224255732626087743/250000000000000000000000000000) (985751925248089124637419/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (3983/12480) (130) (332997042744224255732626087743/250000000000000000000000000000) (985751925248089124637419/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s51_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_16 :=
  LocalHeight.absolute pe context job51 s51_16 b051_24 (3983/12480) (100031602664659041/100000000000000000) ⟨(12766025641025641/40000000000000000),(665994085488448511/500000000000000000),(60391231810361199/500000000000000000),(379667616333376249/125000000000000000),(8699929658641239/1000000000000000000)⟩ ⟨(3983/12480),0,(744372388473542957/1000000000000000000),(1000000),(5)⟩
    b051_24_check rfl (b051_24_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_17 := job51.block.steps[17]'(by decide +kernel)
theorem s51_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_17 :=
  LocalHeight.absolute pe context job51 s51_17 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(7597723827296241/200000000000000000),(191232859940037737/62500000000000000),(138838577119413/50000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(417460190586278099/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_18 := job51.block.steps[18]'(by decide +kernel)
theorem s51_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_18 :=
  LocalHeight.absolute pe context job51 s51_18 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(20051542923187213/500000000000000000),(191232859940037737/62500000000000000),(293132812066937/100000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(107230225165743329/250000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_19 := job51.block.steps[19]'(by decide +kernel)
theorem s51_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_19 :=
  LocalHeight.absolute pe context job51 s51_19 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(42335244895944009/1000000000000000000),(191232859940037737/62500000000000000),(309448740015413/100000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(220348123215252771/500000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_20 := job51.block.steps[20]'(by decide +kernel)
theorem s51_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_20 :=
  LocalHeight.absolute pe context job51 s51_20 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(2948700494285667/62500000000000000),(191232859940037737/62500000000000000),(3448556038382841/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(23261281673970549/50000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_21 := job51.block.steps[21]'(by decide +kernel)
theorem s51_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_21 :=
  LocalHeight.absolute pe context job51 s51_21 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(52577413083380817/1000000000000000000),(191232859940037737/62500000000000000),(3843136911552591/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(491120339234496711/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_22 := job51.block.steps[22]'(by decide +kernel)
theorem s51_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_22 :=
  LocalHeight.absolute pe context job51 s51_22 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(11104035871048467/200000000000000000),(191232859940037737/62500000000000000),(4058237902990259/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(504677268120822851/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_23 := job51.block.steps[23]'(by decide +kernel)
theorem s51_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_23 :=
  LocalHeight.absolute pe context job51 s51_23 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(14665319941571099/250000000000000000),(191232859940037737/62500000000000000),(4287836094012413/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(2075028525376349/4000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_24 := job51.block.steps[24]'(by decide +kernel)
theorem s51_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_24 :=
  LocalHeight.absolute pe context job51 s51_24 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(818583322754433/12500000000000000),(191232859940037737/62500000000000000),(478673650659823/100000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(137026562080338839/250000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_25 := job51.block.steps[25]'(by decide +kernel)
theorem s51_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_25 :=
  LocalHeight.absolute pe context job51 s51_25 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(18276550636778063/250000000000000000),(191232859940037737/62500000000000000),(5343685225187597/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(289557908023865693/500000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_26 := job51.block.steps[26]'(by decide +kernel)
theorem s51_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_26 :=
  LocalHeight.absolute pe context job51 s51_26 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(77242246874367761/1000000000000000000),(191232859940037737/62500000000000000),(5646008669604411/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(59527242145764479/100000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_27 := job51.block.steps[27]'(by decide +kernel)
theorem s51_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_27 :=
  LocalHeight.absolute pe context job51 s51_27 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(40806145677966499/500000000000000000),(191232859940037737/62500000000000000),(37283976967563/6250000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(61187977590797143/100000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_28 := job51.block.steps[28]'(by decide +kernel)
theorem s51_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_28 :=
  LocalHeight.absolute pe context job51 s51_28 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(45554042395194777/500000000000000000),(191232859940037737/62500000000000000),(1664882423197259/250000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(646497384098953909/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_29 := job51.block.steps[29]'(by decide +kernel)
theorem s51_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_29 :=
  LocalHeight.absolute pe context job51 s51_29 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(10170873744950153/100000000000000000),(191232859940037737/62500000000000000),(743438256461393/100000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(34153675615980207/50000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_30 := job51.block.steps[30]'(by decide +kernel)
theorem s51_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_30 :=
  LocalHeight.absolute pe context job51 s51_30 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(53731497011432287/500000000000000000),(191232859940037737/62500000000000000),(6283991162521/800000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(87766300894499197/125000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_31 := job51.block.steps[31]'(by decide +kernel)
theorem s51_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_31 :=
  LocalHeight.absolute pe context job51 s51_31 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(28385700614197391/250000000000000000),(191232859940037737/62500000000000000),(2074847874651051/250000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(721718965472601937/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_32 := job51.block.steps[32]'(by decide +kernel)
theorem s51_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_32 :=
  LocalHeight.absolute pe context job51 s51_32 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(126753790411983147/1000000000000000000),(191232859940037737/62500000000000000),(9265046377214607/1000000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(762550817340328063/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_33 := job51.block.steps[33]'(by decide +kernel)
theorem s51_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_33 :=
  LocalHeight.absolute pe context job51 s51_33 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(141501909730643737/1000000000000000000),(191232859940037737/62500000000000000),(5171528803429403/500000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(402846382625978529/500000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_34 := job51.block.steps[34]'(by decide +kernel)
theorem s51_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_34 :=
  LocalHeight.absolute pe context job51 s51_34 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(149507498184784667/1000000000000000000),(191232859940037737/62500000000000000),(1092822470966047/100000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(828170583555446393/1000000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s51_35 := job51.block.steps[35]'(by decide +kernel)
theorem s51_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job51 s51_35 :=
  LocalHeight.absolute pe context job51 s51_35 b051_21 (11725433294871794871794892137/37018880000000000000000064000) (100031602664659041/100000000000000000) ⟨(316741978549102373/1000000000000000000),(33299671739567291/25000000000000000),(7526214297382893/50000000000000000),(191232859940037737/62500000000000000),(2750636658811739/250000000000000000)⟩ ⟨(11725433294871794871794892137/37018880000000000000000064000),0,(103872746307444121/125000000000000000),(1000000),(5)⟩
    b051_21_check rfl (b051_21_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid51 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job51.block.steps, PrimeHeightJob r job51 s := by
  intro s hs
  change s∈[s51_0,s51_1,s51_2,s51_3,s51_4,s51_5,s51_6,s51_7,s51_8,s51_9,s51_10,s51_11,s51_12,s51_13,s51_14,s51_15,s51_16,s51_17,s51_18,s51_19,s51_20,s51_21,s51_22,s51_23,s51_24,s51_25,s51_26,s51_27,s51_28,s51_29,s51_30,s51_31,s51_32,s51_33,s51_34,s51_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s51_0_paid pe
  · exact s51_1_paid pe
  · exact s51_2_paid pe
  · exact s51_3_paid pe
  · exact s51_4_paid pe
  · exact s51_5_paid pe
  · exact s51_6_paid pe
  · exact s51_7_paid pe
  · exact s51_8_paid pe
  · exact s51_9_paid pe
  · exact s51_10_paid pe
  · exact s51_11_paid pe
  · exact s51_12_paid pe
  · exact s51_13_paid pe
  · exact s51_14_paid pe
  · exact s51_15_paid pe
  · exact s51_16_paid pe
  · exact s51_17_paid pe
  · exact s51_18_paid pe
  · exact s51_19_paid pe
  · exact s51_20_paid pe
  · exact s51_21_paid pe
  · exact s51_22_paid pe
  · exact s51_23_paid pe
  · exact s51_24_paid pe
  · exact s51_25_paid pe
  · exact s51_26_paid pe
  · exact s51_27_paid pe
  · exact s51_28_paid pe
  · exact s51_29_paid pe
  · exact s51_30_paid pe
  · exact s51_31_paid pe
  · exact s51_32_paid pe
  · exact s51_33_paid pe
  · exact s51_34_paid pe
  · exact s51_35_paid pe
#print axioms paid51
end
end ClosedCusp.Dyadic250.Exec
