import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices001
import S8.RealRows.ActualCoupon250J9K8End8MixedD2
import S8.RealRows.Dyadic250Prices002
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K0End3D2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K0End3D2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K0End3D2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K0End3D2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K4End7D2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K4End7D2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K4End7D2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K4End7D2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ8K8End9D2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
/-- plan block 8 (absolute), plan cells all; engine pair fee 0.16689849, Lean charge ≤ 0.16689849. -/
def b008_2 : PairBlock :=
  ⟨.square (352499627166666666666667276387/962490880000000000000001664000) (322258910733820509/1000000000000000000) (542303417165630977/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(214803102861/1000000000000), (8701052073/40000000000), (500000000000372869/500000000000000000), (21/50), (66151/250000), (8324214103316259/6250000000000000), (261965561247/25000000000000000), 5, 869135364944244, (40847437391634347/250000000000000000), 20, [((138669/500000), (7984849095470847/31250000000000000)), ((60561/200000), (13734689043878523/40000000000000000)), ((20517/62500), (424120725144312317/1000000000000000000))]⟩,
   (22971780833333333333333372989/106943431111111111111111296000), 700, (10431155627420931/62500000000000000)⟩

theorem b008_2_check : b008_2.check r 254 = true := by decide +kernel

def b008_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (5335584448765560599171/10000000000000000000000), (21/50), (500000000000372868511847832653/500000000000000000000000000000), (166499807813263637278575357381/125000000000000000000000000000), (64062245454240474880873/500000000000000000000000000000)⟩
theorem b008_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((322258910733820509/1000000000000000000):ℚ):ℝ)*ℓ + (((542303417165630977/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((352499627166666666666667276387/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((22971780833333333333333372989/106943431111111111111111296000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (352499627166666666666667276387/962490880000000000000001664000) (22971780833333333333333372989/106943431111111111111111296000) (130) b008_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (352499627166666666666667276387/962490880000000000000001664000) (22971780833333333333333372989/106943431111111111111111296000) (130) b008_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((322258910733820509/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (352499627166666666666667276387/962490880000000000000001664000) (22971780833333333333333372989/106943431111111111111111296000) (130) b008_2_w := by decide +kernel
  have ed : ((542303417165630977/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (352499627166666666666667276387/962490880000000000000001664000) (22971780833333333333333372989/106943431111111111111111296000) (130) b008_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  LocalHeight.absolute pe context job8 s8_9 b008_2 (352499627166666666666667276387/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(322258910733820509/1000000000000000000),(542303417165630977/1000000000000000000),(339216384766069/125000000000000000),(122562244033338763/40000000000000000),(199037894408811/1000000000000000000)⟩ ⟨(352499627166666666666667276387/962490880000000000000001664000),0,(111565080074214923/1000000000000000000),(1000000),(6)⟩
    b008_2_check rfl (b008_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid8 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job8.block.steps, PrimeHeightJob r job8 s := by
  intro s hs
  change s∈[s8_0,s8_1,s8_2,s8_3,s8_4,s8_5,s8_6,s8_7,s8_8,s8_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid8
def s9_0 := job9.block.steps[0]'(by decide +kernel)
theorem s9_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_0 :=
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K0End3D2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K0End3D2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K0End3D2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K0End3D2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K4End7D2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K4End7D2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K4End7D2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ9K4End7D2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (ActualCoupon250J9K8End8MixedD2.paid pe)
theorem paid9 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job9.block.steps, PrimeHeightJob r job9 s := by
  intro s hs
  change s∈[s9_0,s9_1,s9_2,s9_3,s9_4,s9_5,s9_6,s9_7,s9_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s9_0_paid pe
  · exact s9_1_paid pe
  · exact s9_2_paid pe
  · exact s9_3_paid pe
  · exact s9_4_paid pe
  · exact s9_5_paid pe
  · exact s9_6_paid pe
  · exact s9_7_paid pe
  · exact s9_8_paid pe
#print axioms paid9
def s10_0 := job10.block.steps[0]'(by decide +kernel)
theorem s10_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_0 :=
  S8FlexTree.price_substep r job10 _ s10_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K0End3D2.paid pe)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K0End3D2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K0End3D2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K0End3D2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K4End7D2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K4End7D2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K4End7D2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K4End7D2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K8End9D2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ10K8End9D2.paid pe)
theorem paid10 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job10.block.steps, PrimeHeightJob r job10 s := by
  intro s hs
  change s∈[s10_0,s10_1,s10_2,s10_3,s10_4,s10_5,s10_6,s10_7,s10_8,s10_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid10
def s11_0 := job11.block.steps[0]'(by decide +kernel)
theorem s11_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_0 :=
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K0End3D2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K0End3D2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K0End3D2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K0End3D2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K4End7D2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K4End7D2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K4End7D2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K4End7D2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  S8FlexTree.price_substep r job11 _ s11_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K8End9D2.paid pe)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  S8FlexTree.price_substep r job11 _ s11_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ11K8End9D2.paid pe)
theorem paid11 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job11.block.steps, PrimeHeightJob r job11 s := by
  intro s hs
  change s∈[s11_0,s11_1,s11_2,s11_3,s11_4,s11_5,s11_6,s11_7,s11_8,s11_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid11
end
end ClosedCusp.Dyadic250.Exec
