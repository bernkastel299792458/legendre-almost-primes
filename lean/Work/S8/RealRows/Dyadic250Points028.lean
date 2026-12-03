import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices006
import S8.RealRows.ActualCoupon250J28K4End4MixedD2
import S8.RealRows.Dyadic250Prices007
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s28_0 := job28.block.steps[0]'(by decide +kernel)
theorem s28_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_0 :=
  S8FlexTree.price_substep r job28 _ s28_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ28K0End3D2.paid pe)
def s28_1 := job28.block.steps[1]'(by decide +kernel)
theorem s28_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_1 :=
  S8FlexTree.price_substep r job28 _ s28_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ28K0End3D2.paid pe)
def s28_2 := job28.block.steps[2]'(by decide +kernel)
theorem s28_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_2 :=
  S8FlexTree.price_substep r job28 _ s28_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ28K0End3D2.paid pe)
def s28_3 := job28.block.steps[3]'(by decide +kernel)
theorem s28_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_3 :=
  S8FlexTree.price_substep r job28 _ s28_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ28K0End3D2.paid pe)
def s28_4 := job28.block.steps[4]'(by decide +kernel)
theorem s28_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_4 :=
  S8FlexTree.price_substep r job28 _ s28_4 context.adm context.deg (by decide +kernel) (ActualCoupon250J28K4End4MixedD2.paid pe)
theorem paid28 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job28.block.steps, PrimeHeightJob r job28 s := by
  intro s hs
  change s∈[s28_0,s28_1,s28_2,s28_3,s28_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s28_0_paid pe
  · exact s28_1_paid pe
  · exact s28_2_paid pe
  · exact s28_3_paid pe
  · exact s28_4_paid pe
#print axioms paid28
def s29_0 := job29.block.steps[0]'(by decide +kernel)
theorem s29_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_0 :=
  S8FlexTree.price_substep r job29 _ s29_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ29K0End3D2.paid pe)
def s29_1 := job29.block.steps[1]'(by decide +kernel)
theorem s29_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_1 :=
  S8FlexTree.price_substep r job29 _ s29_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ29K0End3D2.paid pe)
def s29_2 := job29.block.steps[2]'(by decide +kernel)
theorem s29_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_2 :=
  S8FlexTree.price_substep r job29 _ s29_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ29K0End3D2.paid pe)
def s29_3 := job29.block.steps[3]'(by decide +kernel)
theorem s29_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_3 :=
  S8FlexTree.price_substep r job29 _ s29_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ29K0End3D2.paid pe)
def s29_4 := job29.block.steps[4]'(by decide +kernel)
theorem s29_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_4 :=
  S8FlexTree.price_substep r job29 _ s29_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ29K4End4D2.paid pe)
theorem paid29 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job29.block.steps, PrimeHeightJob r job29 s := by
  intro s hs
  change s∈[s29_0,s29_1,s29_2,s29_3,s29_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s29_0_paid pe
  · exact s29_1_paid pe
  · exact s29_2_paid pe
  · exact s29_3_paid pe
  · exact s29_4_paid pe
#print axioms paid29
def s30_0 := job30.block.steps[0]'(by decide +kernel)
/-- plan block 30 (absolute), plan cells all; engine pair fee 0.0799251239, Lean charge ≤ 0.0799251239. -/
def b030_0 : PairBlock :=
  ⟨.square (52463939551282051282051372873/148075520000000000000000256000) (167855176727564901/500000000000000000) (825150091906648311/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(251566288867/1000000000000), (252927888349/1000000000000), (1000000000000006267/1000000000000000000), (21/50), (114261/500000), (66569973962130939/50000000000000000), (10008679289687/200000000000000000), 4, 7979205810947, (163357069995518653/1000000000000000000), 20, [((263523/1000000), (9286824373112987/200000000000000000)), ((71859/250000), (133293697926640393/1000000000000000000)), ((311349/1000000), (106603970329844117/500000000000000000))]⟩,
   (53806724166666666666666759353/213886862222222222222222592000), 700, (9990640487399689/125000000000000000)⟩

theorem b030_0_check : b030_0.check r 254 = true := by decide +kernel

def b030_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3424524041643601974341/10000000000000000000000), (21/50), (250000000000001566532348029113/250000000000000000000000000000), (332999355387707066735407423887/250000000000000000000000000000), (214870764311088197525371/1000000000000000000000000000000)⟩
theorem b030_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((167855176727564901/500000000000000000):ℚ):ℝ)*ℓ + (((825150091906648311/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((52463939551282051282051372873/148075520000000000000000256000):ℚ)*ℓ)) (Real.exp (((53806724166666666666666759353/213886862222222222222222592000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (130) b030_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (130) b030_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((167855176727564901/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (130) b030_0_w := by decide +kernel
  have ed : ((825150091906648311/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (130) b030_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s30_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_0 :=
  LocalHeight.absolute pe context job30 s30_0 b030_0 (52463939551282051282051372873/148075520000000000000000256000) (100031602664659041/100000000000000000) ⟨(167855176727564901/500000000000000000),(825150091906648311/1000000000000000000),(4908484756290541/125000000000000000),(2924338266386368889/1000000000000000000),(2622944756275221/1000000000000000000)⟩ ⟨(52463939551282051282051372873/148075520000000000000000256000),0,(212194243731030533/500000000000000000),(1000000),(6)⟩
    b030_0_check rfl (b030_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s30_1 := job30.block.steps[1]'(by decide +kernel)
theorem s30_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_1 :=
  S8FlexTree.price_substep r job30 _ s30_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ30K0End3D2.paid pe)
def s30_2 := job30.block.steps[2]'(by decide +kernel)
theorem s30_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_2 :=
  S8FlexTree.price_substep r job30 _ s30_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ30K0End3D2.paid pe)
def s30_3 := job30.block.steps[3]'(by decide +kernel)
theorem s30_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_3 :=
  S8FlexTree.price_substep r job30 _ s30_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ30K0End3D2.paid pe)
def s30_4 := job30.block.steps[4]'(by decide +kernel)
theorem s30_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_4 :=
  S8FlexTree.price_substep r job30 _ s30_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ30K4End5D2.paid pe)
def s30_5 := job30.block.steps[5]'(by decide +kernel)
theorem s30_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_5 :=
  LocalHeight.absolute pe context job30 s30_5 b030_0 (52463939551282051282051372873/148075520000000000000000256000) (100031602664659041/100000000000000000) ⟨(167855176727564901/500000000000000000),(825150091906648311/1000000000000000000),(27253372884676443/500000000000000000),(2924338266386368889/1000000000000000000),(3640843103722787/1000000000000000000)⟩ ⟨(52463939551282051282051372873/148075520000000000000000256000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b030_0_check rfl (b030_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid30 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job30.block.steps, PrimeHeightJob r job30 s := by
  intro s hs
  change s∈[s30_0,s30_1,s30_2,s30_3,s30_4,s30_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_0_paid pe
  · exact s30_1_paid pe
  · exact s30_2_paid pe
  · exact s30_3_paid pe
  · exact s30_4_paid pe
  · exact s30_5_paid pe
#print axioms paid30
def s31_0 := job31.block.steps[0]'(by decide +kernel)
theorem s31_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_0 :=
  S8FlexTree.price_substep r job31 _ s31_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ31K0End3D2.paid pe)
def s31_1 := job31.block.steps[1]'(by decide +kernel)
theorem s31_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_1 :=
  S8FlexTree.price_substep r job31 _ s31_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ31K0End3D2.paid pe)
def s31_2 := job31.block.steps[2]'(by decide +kernel)
theorem s31_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_2 :=
  S8FlexTree.price_substep r job31 _ s31_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ31K0End3D2.paid pe)
def s31_3 := job31.block.steps[3]'(by decide +kernel)
theorem s31_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_3 :=
  S8FlexTree.price_substep r job31 _ s31_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ31K0End3D2.paid pe)
def s31_4 := job31.block.steps[4]'(by decide +kernel)
theorem s31_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_4 :=
  S8FlexTree.price_substep r job31 _ s31_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ31K4End4D2.paid pe)
theorem paid31 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job31.block.steps, PrimeHeightJob r job31 s := by
  intro s hs
  change s∈[s31_0,s31_1,s31_2,s31_3,s31_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s31_0_paid pe
  · exact s31_1_paid pe
  · exact s31_2_paid pe
  · exact s31_3_paid pe
  · exact s31_4_paid pe
#print axioms paid31
end
end ClosedCusp.Dyadic250.Exec
