import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices005
import S8.RealRows.Dyadic250Prices006
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s24_0 := job24.block.steps[0]'(by decide +kernel)
theorem s24_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_0 :=
  S8FlexTree.price_substep r job24 _ s24_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ24K0End3D2.paid pe)
def s24_1 := job24.block.steps[1]'(by decide +kernel)
theorem s24_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_1 :=
  S8FlexTree.price_substep r job24 _ s24_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ24K0End3D2.paid pe)
def s24_2 := job24.block.steps[2]'(by decide +kernel)
theorem s24_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_2 :=
  S8FlexTree.price_substep r job24 _ s24_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ24K0End3D2.paid pe)
def s24_3 := job24.block.steps[3]'(by decide +kernel)
theorem s24_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_3 :=
  S8FlexTree.price_substep r job24 _ s24_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ24K0End3D2.paid pe)
def s24_4 := job24.block.steps[4]'(by decide +kernel)
theorem s24_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_4 :=
  S8FlexTree.price_substep r job24 _ s24_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ24K4End4D2.paid pe)
theorem paid24 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job24.block.steps, PrimeHeightJob r job24 s := by
  intro s hs
  change s∈[s24_0,s24_1,s24_2,s24_3,s24_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s24_0_paid pe
  · exact s24_1_paid pe
  · exact s24_2_paid pe
  · exact s24_3_paid pe
  · exact s24_4_paid pe
#print axioms paid24
def s25_0 := job25.block.steps[0]'(by decide +kernel)
theorem s25_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_0 :=
  S8FlexTree.price_substep r job25 _ s25_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ25K0End3D2.paid pe)
def s25_1 := job25.block.steps[1]'(by decide +kernel)
theorem s25_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_1 :=
  S8FlexTree.price_substep r job25 _ s25_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ25K0End3D2.paid pe)
def s25_2 := job25.block.steps[2]'(by decide +kernel)
theorem s25_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_2 :=
  S8FlexTree.price_substep r job25 _ s25_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ25K0End3D2.paid pe)
def s25_3 := job25.block.steps[3]'(by decide +kernel)
theorem s25_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_3 :=
  S8FlexTree.price_substep r job25 _ s25_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ25K0End3D2.paid pe)
def s25_4 := job25.block.steps[4]'(by decide +kernel)
theorem s25_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_4 :=
  S8FlexTree.price_substep r job25 _ s25_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ25K4End4D2.paid pe)
theorem paid25 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job25.block.steps, PrimeHeightJob r job25 s := by
  intro s hs
  change s∈[s25_0,s25_1,s25_2,s25_3,s25_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s25_0_paid pe
  · exact s25_1_paid pe
  · exact s25_2_paid pe
  · exact s25_3_paid pe
  · exact s25_4_paid pe
#print axioms paid25
def s26_0 := job26.block.steps[0]'(by decide +kernel)
theorem s26_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_0 :=
  S8FlexTree.price_substep r job26 _ s26_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ26K0End3D2.paid pe)
def s26_1 := job26.block.steps[1]'(by decide +kernel)
theorem s26_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_1 :=
  S8FlexTree.price_substep r job26 _ s26_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ26K0End3D2.paid pe)
def s26_2 := job26.block.steps[2]'(by decide +kernel)
theorem s26_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_2 :=
  S8FlexTree.price_substep r job26 _ s26_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ26K0End3D2.paid pe)
def s26_3 := job26.block.steps[3]'(by decide +kernel)
theorem s26_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_3 :=
  S8FlexTree.price_substep r job26 _ s26_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ26K0End3D2.paid pe)
def s26_4 := job26.block.steps[4]'(by decide +kernel)
theorem s26_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_4 :=
  S8FlexTree.price_substep r job26 _ s26_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ26K4End4D2.paid pe)
theorem paid26 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job26.block.steps, PrimeHeightJob r job26 s := by
  intro s hs
  change s∈[s26_0,s26_1,s26_2,s26_3,s26_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s26_0_paid pe
  · exact s26_1_paid pe
  · exact s26_2_paid pe
  · exact s26_3_paid pe
  · exact s26_4_paid pe
#print axioms paid26
def s27_0 := job27.block.steps[0]'(by decide +kernel)
/-- plan block 27 (absolute), plan cells all; engine pair fee 0.0889238811, Lean charge ≤ 0.0889238811. -/
def b027_2 : PairBlock :=
  ⟨.square (1371925590833333333333335708073/3849963520000000000000006656000) (335298437960005351/1000000000000000000) (198103433969164389/250000000000000000) (100031602664659041/100000000000000000),
   ⟨(123740745211/500000000000), (15552693119/62500000000), (1000000000000010657/1000000000000000000), (21/50), (116303/500000), (332874220608247503/250000000000000000), (41926463917499/1000000000000000000), 4, 13568607928155, (40839267497618009/250000000000000000), 20, [((260459/1000000), (51109666132675183/1000000000000000000)), ((57283/200000), (73053007489149669/500000000000000000)), ((31237/100000), (11642629479303511/50000000000000000))]⟩,
   (79399559166666666666666803467/320830293333333333333333888000), 700, (88923881106056159/1000000000000000000)⟩

theorem b027_2_check : b027_2.check r 254 = true := by decide +kernel

def b027_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (911427766900114669093/2500000000000000000000), (21/50), (125000000000001332079291325431/125000000000000000000000000000), (166499704993351619735240241957/125000000000000000000000000000), (98335549460088253252681/500000000000000000000000000000)⟩
theorem b027_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335298437960005351/1000000000000000000):ℚ):ℝ)*ℓ + (((198103433969164389/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1371925590833333333333335708073/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((79399559166666666666666803467/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (130) b027_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (130) b027_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335298437960005351/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (130) b027_2_w := by decide +kernel
  have ed : ((198103433969164389/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (130) b027_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s27_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_0 :=
  LocalHeight.absolute pe context job27 s27_0 b027_2 (1371925590833333333333335708073/3849963520000000000000006656000) (100031602664659041/100000000000000000) ⟨(335298437960005351/1000000000000000000),(198103433969164389/250000000000000000),(38440865314491597/1000000000000000000),(2929991347000212739/1000000000000000000),(2577697350693323/1000000000000000000)⟩ ⟨(1371925590833333333333335708073/3849963520000000000000006656000),0,(209947863402371693/500000000000000000),(1000000),(6)⟩
    b027_2_check rfl (b027_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s27_1 := job27.block.steps[1]'(by decide +kernel)
theorem s27_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_1 :=
  S8FlexTree.price_substep r job27 _ s27_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ27K0End3D2.paid pe)
def s27_2 := job27.block.steps[2]'(by decide +kernel)
theorem s27_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_2 :=
  S8FlexTree.price_substep r job27 _ s27_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ27K0End3D2.paid pe)
def s27_3 := job27.block.steps[3]'(by decide +kernel)
theorem s27_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_3 :=
  S8FlexTree.price_substep r job27 _ s27_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ27K0End3D2.paid pe)
def s27_4 := job27.block.steps[4]'(by decide +kernel)
theorem s27_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_4 :=
  S8FlexTree.price_substep r job27 _ s27_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ27K4End5D2.paid pe)
def s27_5 := job27.block.steps[5]'(by decide +kernel)
theorem s27_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_5 :=
  S8FlexTree.price_substep r job27 _ s27_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ27K4End5D2.paid pe)
theorem paid27 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job27.block.steps, PrimeHeightJob r job27 s := by
  intro s hs
  change s∈[s27_0,s27_1,s27_2,s27_3,s27_4,s27_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s27_0_paid pe
  · exact s27_1_paid pe
  · exact s27_2_paid pe
  · exact s27_3_paid pe
  · exact s27_4_paid pe
  · exact s27_5_paid pe
#print axioms paid27
end
end ClosedCusp.Dyadic250.Exec
