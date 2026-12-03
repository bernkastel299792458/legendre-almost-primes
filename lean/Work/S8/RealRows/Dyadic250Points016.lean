import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices003
import S8.RealRows.Dyadic250Prices004
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s16_0 := job16.block.steps[0]'(by decide +kernel)
theorem s16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_0 :=
  S8FlexTree.price_substep r job16 _ s16_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ16K0End3D2.paid pe)
def s16_1 := job16.block.steps[1]'(by decide +kernel)
theorem s16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_1 :=
  S8FlexTree.price_substep r job16 _ s16_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ16K0End3D2.paid pe)
def s16_2 := job16.block.steps[2]'(by decide +kernel)
theorem s16_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_2 :=
  S8FlexTree.price_substep r job16 _ s16_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ16K0End3D2.paid pe)
def s16_3 := job16.block.steps[3]'(by decide +kernel)
theorem s16_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_3 :=
  S8FlexTree.price_substep r job16 _ s16_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ16K0End3D2.paid pe)
def s16_4 := job16.block.steps[4]'(by decide +kernel)
theorem s16_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_4 :=
  S8FlexTree.price_substep r job16 _ s16_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ16K4End4D2.paid pe)
theorem paid16 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job16.block.steps, PrimeHeightJob r job16 s := by
  intro s hs
  change s∈[s16_0,s16_1,s16_2,s16_3,s16_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s16_0_paid pe
  · exact s16_1_paid pe
  · exact s16_2_paid pe
  · exact s16_3_paid pe
  · exact s16_4_paid pe
#print axioms paid16
def s17_0 := job17.block.steps[0]'(by decide +kernel)
theorem s17_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_0 :=
  S8FlexTree.price_substep r job17 _ s17_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ17K0End3D2.paid pe)
def s17_1 := job17.block.steps[1]'(by decide +kernel)
theorem s17_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_1 :=
  S8FlexTree.price_substep r job17 _ s17_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ17K0End3D2.paid pe)
def s17_2 := job17.block.steps[2]'(by decide +kernel)
theorem s17_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_2 :=
  S8FlexTree.price_substep r job17 _ s17_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ17K0End3D2.paid pe)
def s17_3 := job17.block.steps[3]'(by decide +kernel)
theorem s17_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_3 :=
  S8FlexTree.price_substep r job17 _ s17_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ17K0End3D2.paid pe)
def s17_4 := job17.block.steps[4]'(by decide +kernel)
theorem s17_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_4 :=
  S8FlexTree.price_substep r job17 _ s17_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ17K4End4D2.paid pe)
theorem paid17 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job17.block.steps, PrimeHeightJob r job17 s := by
  intro s hs
  change s∈[s17_0,s17_1,s17_2,s17_3,s17_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s17_0_paid pe
  · exact s17_1_paid pe
  · exact s17_2_paid pe
  · exact s17_3_paid pe
  · exact s17_4_paid pe
#print axioms paid17
def s18_0 := job18.block.steps[0]'(by decide +kernel)
theorem s18_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_0 :=
  S8FlexTree.price_substep r job18 _ s18_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ18K0End3D2.paid pe)
def s18_1 := job18.block.steps[1]'(by decide +kernel)
theorem s18_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_1 :=
  S8FlexTree.price_substep r job18 _ s18_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ18K0End3D2.paid pe)
def s18_2 := job18.block.steps[2]'(by decide +kernel)
theorem s18_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_2 :=
  S8FlexTree.price_substep r job18 _ s18_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ18K0End3D2.paid pe)
def s18_3 := job18.block.steps[3]'(by decide +kernel)
theorem s18_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_3 :=
  S8FlexTree.price_substep r job18 _ s18_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ18K0End3D2.paid pe)
def s18_4 := job18.block.steps[4]'(by decide +kernel)
theorem s18_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_4 :=
  S8FlexTree.price_substep r job18 _ s18_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ18K4End4D2.paid pe)
theorem paid18 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job18.block.steps, PrimeHeightJob r job18 s := by
  intro s hs
  change s∈[s18_0,s18_1,s18_2,s18_3,s18_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s18_0_paid pe
  · exact s18_1_paid pe
  · exact s18_2_paid pe
  · exact s18_3_paid pe
  · exact s18_4_paid pe
#print axioms paid18
def s19_0 := job19.block.steps[0]'(by decide +kernel)
theorem s19_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_0 :=
  S8FlexTree.price_substep r job19 _ s19_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ19K0End3D2.paid pe)
def s19_1 := job19.block.steps[1]'(by decide +kernel)
theorem s19_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_1 :=
  S8FlexTree.price_substep r job19 _ s19_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ19K0End3D2.paid pe)
def s19_2 := job19.block.steps[2]'(by decide +kernel)
theorem s19_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_2 :=
  S8FlexTree.price_substep r job19 _ s19_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ19K0End3D2.paid pe)
def s19_3 := job19.block.steps[3]'(by decide +kernel)
theorem s19_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_3 :=
  S8FlexTree.price_substep r job19 _ s19_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ19K0End3D2.paid pe)
def s19_4 := job19.block.steps[4]'(by decide +kernel)
theorem s19_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_4 :=
  S8FlexTree.price_substep r job19 _ s19_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ19K4End5D2.paid pe)
def s19_5 := job19.block.steps[5]'(by decide +kernel)
/-- plan block 19 (absolute), plan cells all; engine pair fee 0.111008262, Lean charge ≤ 0.111008262. -/
def b019_1 : PairBlock :=
  ⟨.square (1385490248166666666666669064273/3849963520000000000000006656000) (166106773663234759/500000000000000000) (22225979093831101/31250000000000000) (100031602664659041/100000000000000000),
   ⟨(29573586821/125000000000), (237950294051/1000000000000), (200000000000008783/200000000000000000), (21/50), (243499/1000000), (332921547016166541/250000000000000000), (26150994611153/1000000000000000000), 4, 55915906031142, (163357069985015903/1000000000000000000), 20, [((258049/1000000), (86826321857554929/1000000000000000000)), ((287147/1000000), (24208889030341567/125000000000000000)), ((63249/200000), (145097031064187449/500000000000000000))]⟩,
   (227714460833333333333333725901/962490880000000000000001664000), 700, (1387603277694471/12500000000000000)⟩

theorem b019_1_check : b019_1.check r 254 = true := by decide +kernel

def b019_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4194224853407337525231/10000000000000000000000), (21/50), (1000000000000043914567598810267/1000000000000000000000000000000), (166499746764306613380622060449/125000000000000000000000000000), (84411897795539792646517/500000000000000000000000000000)⟩
theorem b019_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((166106773663234759/500000000000000000):ℚ):ℝ)*ℓ + (((22225979093831101/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1385490248166666666666669064273/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((227714460833333333333333725901/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (130) b019_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (130) b019_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((166106773663234759/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (130) b019_1_w := by decide +kernel
  have ed : ((22225979093831101/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (130) b019_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s19_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_5 :=
  LocalHeight.absolute pe context job19 s19_5 b019_1 (1385490248166666666666669064273/3849963520000000000000006656000) (100031602664659041/100000000000000000) ⟨(166106773663234759/500000000000000000),(22225979093831101/31250000000000000),(20051911173703419/1000000000000000000),(2962099347114489953/1000000000000000000),(274861379668249/200000000000000000)⟩ ⟨(1385490248166666666666669064273/3849963520000000000000006656000),0,(303265329856316721/1000000000000000000),(1000000),(6)⟩
    b019_1_check rfl (b019_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid19 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job19.block.steps, PrimeHeightJob r job19 s := by
  intro s hs
  change s∈[s19_0,s19_1,s19_2,s19_3,s19_4,s19_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s19_0_paid pe
  · exact s19_1_paid pe
  · exact s19_2_paid pe
  · exact s19_3_paid pe
  · exact s19_4_paid pe
  · exact s19_5_paid pe
#print axioms paid19
end
end ClosedCusp.Dyadic250.Exec
