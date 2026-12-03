import S8.RealRows.Funded254
import RowWheel
import S9High.Substep
import S8.RealRows.ChartBooks254AtJ30MixedAt0
import S8.RealRows.ChartBooks254AtJ5MixedAt0
import S8.RealRows.ChartBooks254AtJ7MixedAt0
import S8.RealRows.ChartBooks254AtJ9MixedAt0
import S8.RealRows.ChartBooks254AtJ10MixedAt0
import S8.RealRows.ChartBooks254AtJ12MixedAt0
import S8.RealRows.ChartBooks254AtJ16MixedAt0
import S8.RealRows.ChartBooks254AtJ22MixedAt0
namespace ClosedCusp.Funded254.CheckedPoint0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s4_0 := job4.block.steps[0]'(by decide +kernel)
theorem s4_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_0 :=
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K0End4MixedD2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K0End4MixedD2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K0End4MixedD2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K0End4MixedD2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K0End4MixedD2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K5End8MixedD2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K5End8MixedD2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K5End8MixedD2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J4K5End8MixedD2.paid pe)
theorem paid4 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job4.block.steps, PrimeHeightJob r job4 s := by
  intro s hs
  change s∈[s4_0,s4_1,s4_2,s4_3,s4_4,s4_5,s4_6,s4_7,s4_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4_0_paid pe
  · exact s4_1_paid pe
  · exact s4_2_paid pe
  · exact s4_3_paid pe
  · exact s4_4_paid pe
  · exact s4_5_paid pe
  · exact s4_6_paid pe
  · exact s4_7_paid pe
  · exact s4_8_paid pe
#print axioms paid4
def s5_0 := job5.block.steps[0]'(by decide +kernel)
theorem s5_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_0 :=
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K0End4MixedD2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K0End4MixedD2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K0End4MixedD2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K0End4MixedD2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K0End4MixedD2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K5End9MixedD2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K5End9MixedD2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K5End9MixedD2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K5End9MixedD2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J5K5End9MixedD2.paid pe)
theorem paid5 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job5.block.steps, PrimeHeightJob r job5 s := by
  intro s hs
  change s∈[s5_0,s5_1,s5_2,s5_3,s5_4,s5_5,s5_6,s5_7,s5_8,s5_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s5_0_paid pe
  · exact s5_1_paid pe
  · exact s5_2_paid pe
  · exact s5_3_paid pe
  · exact s5_4_paid pe
  · exact s5_5_paid pe
  · exact s5_6_paid pe
  · exact s5_7_paid pe
  · exact s5_8_paid pe
  · exact s5_9_paid pe
#print axioms paid5
def s6_0 := job6.block.steps[0]'(by decide +kernel)
theorem s6_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_0 :=
  S8FlexTree.price_substep r job6 _ s6_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K0End4MixedD2.paid pe)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K0End4MixedD2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K0End4MixedD2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K0End4MixedD2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K0End4MixedD2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K5End9MixedD2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K5End9MixedD2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K5End9MixedD2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K5End9MixedD2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J6K5End9MixedD2.paid pe)
theorem paid6 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job6.block.steps, PrimeHeightJob r job6 s := by
  intro s hs
  change s∈[s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid6
def s7_0 := job7.block.steps[0]'(by decide +kernel)
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.180718716, Lean charge ≤ 0.180718716. -/
def b007_0 : PairBlock :=
  ⟨.square (79035799611111111111111247811/213886862222222222222222592000) (160892415930169951/500000000000000000) (510206775795451553/1000000000000000000) (250069444921220767/250000000000000000),
   ⟨(106039951949/500000000000), (107401551431/500000000000), (40000000000027341/40000000000000000), (21/50), (267327/1000000), (332976789468337617/250000000000000000), (7736843887461/1000000000000000000), 5, 2159277694525826, (81694874783235087/500000000000000000), 20, [((139917/500000), (13861673068838229/50000000000000000)), ((19053/62500), (2267813643052417/6250000000000000)), ((329861/1000000), (441708244764227877/1000000000000000000))]⟩,
   (12757810833333333333333355361/60155680000000000000000104000), 700, (90359357767562119/500000000000000000)⟩

theorem b007_0_check : b007_0.check r 258 = true := by decide +kernel

def b007_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (694057356975349217579/1250000000000000000000), (21/50), (125000000000085440578528166031/125000000000000000000000000000), (66599948393936040693416364849/50000000000000000000000000000), (17202021319768861211717/200000000000000000000000000000)⟩
theorem b007_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((160892415930169951/500000000000000000):ℚ):ℝ)*ℓ + (((510206775795451553/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((79035799611111111111111247811/213886862222222222222222592000):ℚ)*ℓ)) (Real.exp (((12757810833333333333333355361/60155680000000000000000104000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (3302/25) b007_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (3302/25) b007_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((160892415930169951/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (3302/25) b007_0_w := by decide +kernel
  have ed : ((510206775795451553/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (3302/25) b007_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  LocalHeight.absolute pe context job7 s7_0 b007_0 (79035799611111111111111247811/213886862222222222222222592000) (250069444921220767/250000000000000000) ⟨(160892415930169951/500000000000000000),(510206775795451553/1000000000000000000),(174145848247501/50000000000000000),(1535684056568944477/500000000000000000),(31572287553153/125000000000000000)⟩ ⟨(79035799611111111111111247811/213886862222222222222222592000),0,(25278216746346117/200000000000000000),(1000000),(6)⟩
    b007_0_check rfl (b007_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K0End4MixedD2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K0End4MixedD2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K0End4MixedD2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K0End4MixedD2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K5End9MixedD2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K5End9MixedD2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K5End9MixedD2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K5End9MixedD2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J7K5End9MixedD2.paid pe)
theorem paid7 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job7.block.steps, PrimeHeightJob r job7 s := by
  intro s hs
  change s∈[s7_0,s7_1,s7_2,s7_3,s7_4,s7_5,s7_6,s7_7,s7_8,s7_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid7
def s8_0 := job8.block.steps[0]'(by decide +kernel)
theorem s8_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_0 :=
  S8FlexTree.price_substep r job8 _ s8_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K0End4MixedD2.paid pe)
def s8_1 := job8.block.steps[1]'(by decide +kernel)
theorem s8_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_1 :=
  S8FlexTree.price_substep r job8 _ s8_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K0End4MixedD2.paid pe)
def s8_2 := job8.block.steps[2]'(by decide +kernel)
theorem s8_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_2 :=
  S8FlexTree.price_substep r job8 _ s8_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K0End4MixedD2.paid pe)
def s8_3 := job8.block.steps[3]'(by decide +kernel)
theorem s8_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_3 :=
  S8FlexTree.price_substep r job8 _ s8_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K0End4MixedD2.paid pe)
def s8_4 := job8.block.steps[4]'(by decide +kernel)
theorem s8_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_4 :=
  S8FlexTree.price_substep r job8 _ s8_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K0End4MixedD2.paid pe)
def s8_5 := job8.block.steps[5]'(by decide +kernel)
theorem s8_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_5 :=
  S8FlexTree.price_substep r job8 _ s8_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K5End9MixedD2.paid pe)
def s8_6 := job8.block.steps[6]'(by decide +kernel)
theorem s8_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_6 :=
  S8FlexTree.price_substep r job8 _ s8_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K5End9MixedD2.paid pe)
def s8_7 := job8.block.steps[7]'(by decide +kernel)
theorem s8_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_7 :=
  S8FlexTree.price_substep r job8 _ s8_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K5End9MixedD2.paid pe)
def s8_8 := job8.block.steps[8]'(by decide +kernel)
theorem s8_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_8 :=
  S8FlexTree.price_substep r job8 _ s8_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K5End9MixedD2.paid pe)
def s8_9 := job8.block.steps[9]'(by decide +kernel)
theorem s8_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job8 s8_9 :=
  S8FlexTree.price_substep r job8 _ s8_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J8K5End9MixedD2.paid pe)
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
  S8FlexTree.price_substep r job9 _ s9_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K0End4MixedD2.paid pe)
def s9_1 := job9.block.steps[1]'(by decide +kernel)
theorem s9_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_1 :=
  S8FlexTree.price_substep r job9 _ s9_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K0End4MixedD2.paid pe)
def s9_2 := job9.block.steps[2]'(by decide +kernel)
theorem s9_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_2 :=
  S8FlexTree.price_substep r job9 _ s9_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K0End4MixedD2.paid pe)
def s9_3 := job9.block.steps[3]'(by decide +kernel)
theorem s9_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_3 :=
  S8FlexTree.price_substep r job9 _ s9_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K0End4MixedD2.paid pe)
def s9_4 := job9.block.steps[4]'(by decide +kernel)
theorem s9_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_4 :=
  S8FlexTree.price_substep r job9 _ s9_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K0End4MixedD2.paid pe)
def s9_5 := job9.block.steps[5]'(by decide +kernel)
theorem s9_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_5 :=
  S8FlexTree.price_substep r job9 _ s9_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K5End8MixedD2.paid pe)
def s9_6 := job9.block.steps[6]'(by decide +kernel)
theorem s9_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_6 :=
  S8FlexTree.price_substep r job9 _ s9_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K5End8MixedD2.paid pe)
def s9_7 := job9.block.steps[7]'(by decide +kernel)
theorem s9_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_7 :=
  S8FlexTree.price_substep r job9 _ s9_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K5End8MixedD2.paid pe)
def s9_8 := job9.block.steps[8]'(by decide +kernel)
theorem s9_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job9 s9_8 :=
  S8FlexTree.price_substep r job9 _ s9_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J9K5End8MixedD2.paid pe)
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
  S8FlexTree.price_substep r job10 _ s10_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K0End4MixedD2.paid pe)
def s10_1 := job10.block.steps[1]'(by decide +kernel)
theorem s10_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_1 :=
  S8FlexTree.price_substep r job10 _ s10_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K0End4MixedD2.paid pe)
def s10_2 := job10.block.steps[2]'(by decide +kernel)
theorem s10_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_2 :=
  S8FlexTree.price_substep r job10 _ s10_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K0End4MixedD2.paid pe)
def s10_3 := job10.block.steps[3]'(by decide +kernel)
theorem s10_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_3 :=
  S8FlexTree.price_substep r job10 _ s10_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K0End4MixedD2.paid pe)
def s10_4 := job10.block.steps[4]'(by decide +kernel)
theorem s10_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_4 :=
  S8FlexTree.price_substep r job10 _ s10_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K0End4MixedD2.paid pe)
def s10_5 := job10.block.steps[5]'(by decide +kernel)
theorem s10_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_5 :=
  S8FlexTree.price_substep r job10 _ s10_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K5End9MixedD2.paid pe)
def s10_6 := job10.block.steps[6]'(by decide +kernel)
theorem s10_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_6 :=
  S8FlexTree.price_substep r job10 _ s10_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K5End9MixedD2.paid pe)
def s10_7 := job10.block.steps[7]'(by decide +kernel)
theorem s10_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_7 :=
  S8FlexTree.price_substep r job10 _ s10_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K5End9MixedD2.paid pe)
def s10_8 := job10.block.steps[8]'(by decide +kernel)
theorem s10_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_8 :=
  S8FlexTree.price_substep r job10 _ s10_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K5End9MixedD2.paid pe)
def s10_9 := job10.block.steps[9]'(by decide +kernel)
theorem s10_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job10 s10_9 :=
  S8FlexTree.price_substep r job10 _ s10_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J10K5End9MixedD2.paid pe)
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
  S8FlexTree.price_substep r job11 _ s11_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K0End4MixedD2.paid pe)
def s11_1 := job11.block.steps[1]'(by decide +kernel)
theorem s11_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_1 :=
  S8FlexTree.price_substep r job11 _ s11_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K0End4MixedD2.paid pe)
def s11_2 := job11.block.steps[2]'(by decide +kernel)
theorem s11_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_2 :=
  S8FlexTree.price_substep r job11 _ s11_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K0End4MixedD2.paid pe)
def s11_3 := job11.block.steps[3]'(by decide +kernel)
theorem s11_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_3 :=
  S8FlexTree.price_substep r job11 _ s11_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K0End4MixedD2.paid pe)
def s11_4 := job11.block.steps[4]'(by decide +kernel)
theorem s11_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_4 :=
  S8FlexTree.price_substep r job11 _ s11_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K0End4MixedD2.paid pe)
def s11_5 := job11.block.steps[5]'(by decide +kernel)
theorem s11_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_5 :=
  S8FlexTree.price_substep r job11 _ s11_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K5End9MixedD2.paid pe)
def s11_6 := job11.block.steps[6]'(by decide +kernel)
theorem s11_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_6 :=
  S8FlexTree.price_substep r job11 _ s11_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K5End9MixedD2.paid pe)
def s11_7 := job11.block.steps[7]'(by decide +kernel)
theorem s11_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_7 :=
  S8FlexTree.price_substep r job11 _ s11_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K5End9MixedD2.paid pe)
def s11_8 := job11.block.steps[8]'(by decide +kernel)
theorem s11_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_8 :=
  S8FlexTree.price_substep r job11 _ s11_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K5End9MixedD2.paid pe)
def s11_9 := job11.block.steps[9]'(by decide +kernel)
theorem s11_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job11 s11_9 :=
  S8FlexTree.price_substep r job11 _ s11_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J11K5End9MixedD2.paid pe)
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
end ClosedCusp.Funded254.CheckedPoint0

namespace ClosedCusp.Funded254.CheckedPoint8
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s12_0 := job12.block.steps[0]'(by decide +kernel)
theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  S8FlexTree.price_substep r job12 _ s12_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K0End4MixedD2.paid pe)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  S8FlexTree.price_substep r job12 _ s12_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K0End4MixedD2.paid pe)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  S8FlexTree.price_substep r job12 _ s12_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K0End4MixedD2.paid pe)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  S8FlexTree.price_substep r job12 _ s12_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K0End4MixedD2.paid pe)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  S8FlexTree.price_substep r job12 _ s12_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K0End4MixedD2.paid pe)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  S8FlexTree.price_substep r job12 _ s12_5 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K5End9MixedD2.paid pe)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  S8FlexTree.price_substep r job12 _ s12_6 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K5End9MixedD2.paid pe)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  S8FlexTree.price_substep r job12 _ s12_7 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K5End9MixedD2.paid pe)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  S8FlexTree.price_substep r job12 _ s12_8 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K5End9MixedD2.paid pe)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  S8FlexTree.price_substep r job12 _ s12_9 context.adm context.deg (by decide +kernel) (GroupedCoupon254J12K5End9MixedD2.paid pe)
theorem paid12 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job12.block.steps, PrimeHeightJob r job12 s := by
  intro s hs
  change s∈[s12_0,s12_1,s12_2,s12_3,s12_4,s12_5,s12_6,s12_7,s12_8,s12_9] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s12_0_paid pe
  · exact s12_1_paid pe
  · exact s12_2_paid pe
  · exact s12_3_paid pe
  · exact s12_4_paid pe
  · exact s12_5_paid pe
  · exact s12_6_paid pe
  · exact s12_7_paid pe
  · exact s12_8_paid pe
  · exact s12_9_paid pe
#print axioms paid12
def s13_0 := job13.block.steps[0]'(by decide +kernel)
theorem s13_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_0 :=
  S8FlexTree.price_substep r job13 _ s13_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J13K0End4MixedD2.paid pe)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  S8FlexTree.price_substep r job13 _ s13_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J13K0End4MixedD2.paid pe)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  S8FlexTree.price_substep r job13 _ s13_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J13K0End4MixedD2.paid pe)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  S8FlexTree.price_substep r job13 _ s13_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J13K0End4MixedD2.paid pe)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  S8FlexTree.price_substep r job13 _ s13_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J13K0End4MixedD2.paid pe)
theorem paid13 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job13.block.steps, PrimeHeightJob r job13 s := by
  intro s hs
  change s∈[s13_0,s13_1,s13_2,s13_3,s13_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s13_0_paid pe
  · exact s13_1_paid pe
  · exact s13_2_paid pe
  · exact s13_3_paid pe
  · exact s13_4_paid pe
#print axioms paid13
def s14_0 := job14.block.steps[0]'(by decide +kernel)
theorem s14_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_0 :=
  S8FlexTree.price_substep r job14 _ s14_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J14K0End4MixedD2.paid pe)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  S8FlexTree.price_substep r job14 _ s14_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J14K0End4MixedD2.paid pe)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  S8FlexTree.price_substep r job14 _ s14_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J14K0End4MixedD2.paid pe)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  S8FlexTree.price_substep r job14 _ s14_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J14K0End4MixedD2.paid pe)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  S8FlexTree.price_substep r job14 _ s14_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J14K0End4MixedD2.paid pe)
theorem paid14 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job14.block.steps, PrimeHeightJob r job14 s := by
  intro s hs
  change s∈[s14_0,s14_1,s14_2,s14_3,s14_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s14_0_paid pe
  · exact s14_1_paid pe
  · exact s14_2_paid pe
  · exact s14_3_paid pe
  · exact s14_4_paid pe
#print axioms paid14
def s15_0 := job15.block.steps[0]'(by decide +kernel)
theorem s15_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_0 :=
  S8FlexTree.price_substep r job15 _ s15_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J15K0End4MixedD2.paid pe)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  S8FlexTree.price_substep r job15 _ s15_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J15K0End4MixedD2.paid pe)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  S8FlexTree.price_substep r job15 _ s15_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J15K0End4MixedD2.paid pe)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  S8FlexTree.price_substep r job15 _ s15_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J15K0End4MixedD2.paid pe)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  S8FlexTree.price_substep r job15 _ s15_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J15K0End4MixedD2.paid pe)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.125780437, Lean charge ≤ 0.125780437. -/
def b015_0 : PairBlock :=
  ⟨.square (1395974464833333333333335748773/3849963520000000000000006656000) (330785845252439317/1000000000000000000) (665605577872221027/1000000000000000000) (250069444921220767/250000000000000000),
   ⟨(231142296641/1000000000000), (58125974031/250000000000), (12500000000000689/12500000000000000), (21/50), (124473/500000), (332947863760298853/250000000000000000), (17378746567049/1000000000000000000), 4, 190521788636579, (163357069983780769/1000000000000000000), 20, [((263041/1000000), (64638194959448337/500000000000000000)), ((9101/31250), (57771669187522551/250000000000000000)), ((159711/500000), (323479588912400641/1000000000000000000))]⟩,
   (74157450833333333333333461217/320830293333333333333333888000), 700, (25156087362286749/200000000000000000)⟩

theorem b015_0_check : b015_0.check r 258 = true := by decide +kernel

def b015_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4502507949099070349483/10000000000000000000000), (21/50), (500000000000027559703118519081/500000000000000000000000000000), (83249912488559694998819361957/62500000000000000000000000000), (29170480101667060212681/250000000000000000000000000000)⟩
theorem b015_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((330785845252439317/1000000000000000000):ℚ):ℝ)*ℓ + (((665605577872221027/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1395974464833333333333335748773/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((74157450833333333333333461217/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (3302/25) b015_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (3302/25) b015_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((330785845252439317/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (3302/25) b015_0_w := by decide +kernel
  have ed : ((665605577872221027/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (3302/25) b015_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_0 (1395974464833333333333335748773/3849963520000000000000006656000) (250069444921220767/250000000000000000) ⟨(330785845252439317/1000000000000000000),(665605577872221027/1000000000000000000),(4933408401340843/250000000000000000),(93076001174784107/31250000000000000),(1345641202644801/1000000000000000000)⟩ ⟨(1395974464833333333333335748773/3849963520000000000000006656000),0,(300848885881054689/1000000000000000000),(1000000),(6)⟩
    b015_0_check rfl (b015_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid15 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job15.block.steps, PrimeHeightJob r job15 s := by
  intro s hs
  change s∈[s15_0,s15_1,s15_2,s15_3,s15_4,s15_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s15_0_paid pe
  · exact s15_1_paid pe
  · exact s15_2_paid pe
  · exact s15_3_paid pe
  · exact s15_4_paid pe
  · exact s15_5_paid pe
#print axioms paid15
def s16_0 := job16.block.steps[0]'(by decide +kernel)
theorem s16_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_0 :=
  S8FlexTree.price_substep r job16 _ s16_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J16K0End4MixedD2.paid pe)
def s16_1 := job16.block.steps[1]'(by decide +kernel)
theorem s16_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_1 :=
  S8FlexTree.price_substep r job16 _ s16_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J16K0End4MixedD2.paid pe)
def s16_2 := job16.block.steps[2]'(by decide +kernel)
theorem s16_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_2 :=
  S8FlexTree.price_substep r job16 _ s16_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J16K0End4MixedD2.paid pe)
def s16_3 := job16.block.steps[3]'(by decide +kernel)
theorem s16_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_3 :=
  S8FlexTree.price_substep r job16 _ s16_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J16K0End4MixedD2.paid pe)
def s16_4 := job16.block.steps[4]'(by decide +kernel)
theorem s16_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job16 s16_4 :=
  S8FlexTree.price_substep r job16 _ s16_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J16K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job17 _ s17_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J17K0End4MixedD2.paid pe)
def s17_1 := job17.block.steps[1]'(by decide +kernel)
theorem s17_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_1 :=
  S8FlexTree.price_substep r job17 _ s17_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J17K0End4MixedD2.paid pe)
def s17_2 := job17.block.steps[2]'(by decide +kernel)
theorem s17_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_2 :=
  S8FlexTree.price_substep r job17 _ s17_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J17K0End4MixedD2.paid pe)
def s17_3 := job17.block.steps[3]'(by decide +kernel)
theorem s17_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_3 :=
  S8FlexTree.price_substep r job17 _ s17_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J17K0End4MixedD2.paid pe)
def s17_4 := job17.block.steps[4]'(by decide +kernel)
theorem s17_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job17 s17_4 :=
  S8FlexTree.price_substep r job17 _ s17_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J17K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job18 _ s18_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J18K0End4MixedD2.paid pe)
def s18_1 := job18.block.steps[1]'(by decide +kernel)
theorem s18_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_1 :=
  S8FlexTree.price_substep r job18 _ s18_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J18K0End4MixedD2.paid pe)
def s18_2 := job18.block.steps[2]'(by decide +kernel)
theorem s18_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_2 :=
  S8FlexTree.price_substep r job18 _ s18_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J18K0End4MixedD2.paid pe)
def s18_3 := job18.block.steps[3]'(by decide +kernel)
theorem s18_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_3 :=
  S8FlexTree.price_substep r job18 _ s18_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J18K0End4MixedD2.paid pe)
def s18_4 := job18.block.steps[4]'(by decide +kernel)
theorem s18_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job18 s18_4 :=
  S8FlexTree.price_substep r job18 _ s18_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J18K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job19 _ s19_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J19K0End4MixedD2.paid pe)
def s19_1 := job19.block.steps[1]'(by decide +kernel)
theorem s19_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_1 :=
  S8FlexTree.price_substep r job19 _ s19_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J19K0End4MixedD2.paid pe)
def s19_2 := job19.block.steps[2]'(by decide +kernel)
theorem s19_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_2 :=
  S8FlexTree.price_substep r job19 _ s19_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J19K0End4MixedD2.paid pe)
def s19_3 := job19.block.steps[3]'(by decide +kernel)
theorem s19_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_3 :=
  S8FlexTree.price_substep r job19 _ s19_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J19K0End4MixedD2.paid pe)
def s19_4 := job19.block.steps[4]'(by decide +kernel)
theorem s19_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_4 :=
  S8FlexTree.price_substep r job19 _ s19_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J19K0End4MixedD2.paid pe)
def s19_5 := job19.block.steps[5]'(by decide +kernel)
/-- plan block 19 (absolute), plan cells all; engine pair fee 0.110472244, Lean charge ≤ 0.110472244. -/
def b019_1 : PairBlock :=
  ⟨.square (1385490248166666666666669064273/3849963520000000000000006656000) (332213630087966879/1000000000000000000) (142246554380695969/200000000000000000) (250069444921220767/250000000000000000),
   ⟨(29573586821/125000000000), (237950294051/1000000000000), (1000000000000026847/1000000000000000000), (21/50), (243499/1000000), (332933734225646997/250000000000000000), (22088591451001/1000000000000000000), 4, 92788879911415, (40839267496080297/250000000000000000), 20, [((258049/1000000), (86826321857554929/1000000000000000000)), ((287147/1000000), (24208889030341567/125000000000000000)), ((63249/200000), (145097031064187449/500000000000000000))]⟩,
   (227714460833333333333333725901/962490880000000000000001664000), 700, (55236122108321881/500000000000000000)⟩

theorem b019_1_check : b019_1.check r 258 = true := by decide +kernel

def b019_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4194224853407337525231/10000000000000000000000), (21/50), (1000000000000026846665312030553/1000000000000000000000000000000), (41624950670823390669619804047/31250000000000000000000000000), (16443058869776793398651/125000000000000000000000000000)⟩
theorem b019_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332213630087966879/1000000000000000000):ℚ):ℝ)*ℓ + (((142246554380695969/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1385490248166666666666669064273/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((227714460833333333333333725901/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (3302/25) b019_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (3302/25) b019_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332213630087966879/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (3302/25) b019_1_w := by decide +kernel
  have ed : ((142246554380695969/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1385490248166666666666669064273/3849963520000000000000006656000) (227714460833333333333333725901/962490880000000000000001664000) (3302/25) b019_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s19_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job19 s19_5 :=
  LocalHeight.absolute pe context job19 s19_5 b019_1 (1385490248166666666666669064273/3849963520000000000000006656000) (250069444921220767/250000000000000000) ⟨(332213630087966879/1000000000000000000),(142246554380695969/200000000000000000),(4933408401340843/250000000000000000),(740707804288611201/250000000000000000),(66577118340951/50000000000000000)⟩ ⟨(1385490248166666666666669064273/3849963520000000000000006656000),0,(300848885881054689/1000000000000000000),(1000000),(6)⟩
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
end ClosedCusp.Funded254.CheckedPoint8

namespace ClosedCusp.Funded254.CheckedPoint16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s20_0 := job20.block.steps[0]'(by decide +kernel)
theorem s20_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_0 :=
  S8FlexTree.price_substep r job20 _ s20_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J20K0End4MixedD2.paid pe)
def s20_1 := job20.block.steps[1]'(by decide +kernel)
theorem s20_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_1 :=
  S8FlexTree.price_substep r job20 _ s20_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J20K0End4MixedD2.paid pe)
def s20_2 := job20.block.steps[2]'(by decide +kernel)
theorem s20_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_2 :=
  S8FlexTree.price_substep r job20 _ s20_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J20K0End4MixedD2.paid pe)
def s20_3 := job20.block.steps[3]'(by decide +kernel)
theorem s20_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_3 :=
  S8FlexTree.price_substep r job20 _ s20_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J20K0End4MixedD2.paid pe)
def s20_4 := job20.block.steps[4]'(by decide +kernel)
theorem s20_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_4 :=
  S8FlexTree.price_substep r job20 _ s20_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J20K0End4MixedD2.paid pe)
theorem paid20 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job20.block.steps, PrimeHeightJob r job20 s := by
  intro s hs
  change s∈[s20_0,s20_1,s20_2,s20_3,s20_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s20_0_paid pe
  · exact s20_1_paid pe
  · exact s20_2_paid pe
  · exact s20_3_paid pe
  · exact s20_4_paid pe
#print axioms paid20
def s21_0 := job21.block.steps[0]'(by decide +kernel)
theorem s21_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_0 :=
  S8FlexTree.price_substep r job21 _ s21_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J21K0End4MixedD2.paid pe)
def s21_1 := job21.block.steps[1]'(by decide +kernel)
theorem s21_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_1 :=
  S8FlexTree.price_substep r job21 _ s21_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J21K0End4MixedD2.paid pe)
def s21_2 := job21.block.steps[2]'(by decide +kernel)
theorem s21_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_2 :=
  S8FlexTree.price_substep r job21 _ s21_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J21K0End4MixedD2.paid pe)
def s21_3 := job21.block.steps[3]'(by decide +kernel)
theorem s21_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_3 :=
  S8FlexTree.price_substep r job21 _ s21_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J21K0End4MixedD2.paid pe)
def s21_4 := job21.block.steps[4]'(by decide +kernel)
theorem s21_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_4 :=
  S8FlexTree.price_substep r job21 _ s21_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J21K0End4MixedD2.paid pe)
def s21_5 := job21.block.steps[5]'(by decide +kernel)
/-- plan block 21 (absolute), plan cells all; engine pair fee 0.103312579, Lean charge ≤ 0.103312579. -/
def b021_0 : PairBlock :=
  ⟨.square (1380248139833333333333335722023/3849963520000000000000006656000) (332800420343075163/1000000000000000000) (91722697010633769/125000000000000000) (250069444921220767/250000000000000000),
   ⟨(239311893531/1000000000000), (120336746507/500000000000), (1000000000000018737/1000000000000000000), (21/50), (30097/125000), (166462647084301863/125000000000000000), (12450971899379/500000000000000000), 4, 64759017939008, (163357069984777177/1000000000000000000), 20, [((255553/1000000), (32831064755176533/500000000000000000)), ((57021/200000), (175089838450242231/1000000000000000000)), ((9833/31250), (68428070894269347/250000000000000000))]⟩,
   (12796417500000000000000022057/53471715555555555555555648000), 700, (25828144840462697/250000000000000000)⟩

theorem b021_0_check : b021_0.check r 258 = true := by decide +kernel

def b021_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2020936027529561166169/5000000000000000000000), (21/50), (500000000000009368137620303249/500000000000000000000000000000), (332999580986159405971335029301/250000000000000000000000000000), (139671280198009554990233/1000000000000000000000000000000)⟩
theorem b021_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332800420343075163/1000000000000000000):ℚ):ℝ)*ℓ + (((91722697010633769/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1380248139833333333333335722023/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((12796417500000000000000022057/53471715555555555555555648000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (3302/25) b021_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (3302/25) b021_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332800420343075163/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (3302/25) b021_0_w := by decide +kernel
  have ed : ((91722697010633769/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (3302/25) b021_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s21_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_5 :=
  LocalHeight.absolute pe context job21 s21_5 b021_0 (1380248139833333333333335722023/3849963520000000000000006656000) (250069444921220767/250000000000000000) ⟨(332800420343075163/1000000000000000000),(91722697010633769/125000000000000000),(4933408401340843/250000000000000000),(2956219527828993989/1000000000000000000),(26511738590883/20000000000000000)⟩ ⟨(1380248139833333333333335722023/3849963520000000000000006656000),0,(300848885881054689/1000000000000000000),(1000000),(6)⟩
    b021_0_check rfl (b021_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid21 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job21.block.steps, PrimeHeightJob r job21 s := by
  intro s hs
  change s∈[s21_0,s21_1,s21_2,s21_3,s21_4,s21_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s21_0_paid pe
  · exact s21_1_paid pe
  · exact s21_2_paid pe
  · exact s21_3_paid pe
  · exact s21_4_paid pe
  · exact s21_5_paid pe
#print axioms paid21
def s22_0 := job22.block.steps[0]'(by decide +kernel)
theorem s22_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_0 :=
  S8FlexTree.price_substep r job22 _ s22_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J22K0End4MixedD2.paid pe)
def s22_1 := job22.block.steps[1]'(by decide +kernel)
theorem s22_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_1 :=
  S8FlexTree.price_substep r job22 _ s22_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J22K0End4MixedD2.paid pe)
def s22_2 := job22.block.steps[2]'(by decide +kernel)
theorem s22_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_2 :=
  S8FlexTree.price_substep r job22 _ s22_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J22K0End4MixedD2.paid pe)
def s22_3 := job22.block.steps[3]'(by decide +kernel)
theorem s22_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_3 :=
  S8FlexTree.price_substep r job22 _ s22_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J22K0End4MixedD2.paid pe)
def s22_4 := job22.block.steps[4]'(by decide +kernel)
theorem s22_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_4 :=
  S8FlexTree.price_substep r job22 _ s22_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J22K0End4MixedD2.paid pe)
theorem paid22 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job22.block.steps, PrimeHeightJob r job22 s := by
  intro s hs
  change s∈[s22_0,s22_1,s22_2,s22_3,s22_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s22_0_paid pe
  · exact s22_1_paid pe
  · exact s22_2_paid pe
  · exact s22_3_paid pe
  · exact s22_4_paid pe
#print axioms paid22
def s23_0 := job23.block.steps[0]'(by decide +kernel)
theorem s23_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_0 :=
  S8FlexTree.price_substep r job23 _ s23_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J23K0End4MixedD2.paid pe)
def s23_1 := job23.block.steps[1]'(by decide +kernel)
theorem s23_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_1 :=
  S8FlexTree.price_substep r job23 _ s23_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J23K0End4MixedD2.paid pe)
def s23_2 := job23.block.steps[2]'(by decide +kernel)
theorem s23_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_2 :=
  S8FlexTree.price_substep r job23 _ s23_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J23K0End4MixedD2.paid pe)
def s23_3 := job23.block.steps[3]'(by decide +kernel)
theorem s23_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_3 :=
  S8FlexTree.price_substep r job23 _ s23_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J23K0End4MixedD2.paid pe)
def s23_4 := job23.block.steps[4]'(by decide +kernel)
theorem s23_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_4 :=
  S8FlexTree.price_substep r job23 _ s23_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J23K0End4MixedD2.paid pe)
def s23_5 := job23.block.steps[5]'(by decide +kernel)
/-- plan block 23 (absolute), plan cells all; engine pair fee 0.101434596, Lean charge ≤ 0.101434596. -/
def b023_1 : PairBlock :=
  ⟨.square (460803269166666666666667464191/1283321173333333333333335552000) (83618574060889987/250000000000000000) (149642487891033683/200000000000000000) (250069444921220767/250000000000000000),
   ⟨(48407018499/200000000000), (243396691977/1000000000000), (1000000000000013077/1000000000000000000), (21/50), (238053/1000000), (332915779128832353/250000000000000000), (28073623722549/1000000000000000000), 4, 45196476220302, (81678534992715267/500000000000000000), 20, [((128187/500000), (57554589894989851/1000000000000000000)), ((285053/1000000), (5112262560561757/31250000000000000)), ((78433/250000), (4054006130135783/15625000000000000))]⟩,
   (232956569166666666666667068151/962490880000000000000001664000), 700, (101434595871757921/1000000000000000000)⟩

theorem b023_1_check : b023_1.check r 258 = true := by decide +kernel

def b023_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3944370936857854950267/10000000000000000000000), (21/50), (31250000000000408626180630399/31250000000000000000000000000), (332999591217196718643546968469/250000000000000000000000000000), (136260934427118817677177/1000000000000000000000000000000)⟩
theorem b023_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((83618574060889987/250000000000000000):ℚ):ℝ)*ℓ + (((149642487891033683/200000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((460803269166666666666667464191/1283321173333333333333335552000):ℚ)*ℓ)) (Real.exp (((232956569166666666666667068151/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (3302/25) b023_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (3302/25) b023_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((83618574060889987/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (3302/25) b023_1_w := by decide +kernel
  have ed : ((149642487891033683/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (3302/25) b023_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s23_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_5 :=
  LocalHeight.absolute pe context job23 s23_5 b023_1 (460803269166666666666667464191/1283321173333333333333335552000) (250069444921220767/250000000000000000) ⟨(83618574060889987/250000000000000000),(149642487891033683/200000000000000000),(27253372884676443/500000000000000000),(2940732661775121149/1000000000000000000),(1811573550333973/500000000000000000)⟩ ⟨(460803269166666666666667464191/1283321173333333333333335552000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b023_1_check rfl (b023_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid23 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job23.block.steps, PrimeHeightJob r job23 s := by
  intro s hs
  change s∈[s23_0,s23_1,s23_2,s23_3,s23_4,s23_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s23_0_paid pe
  · exact s23_1_paid pe
  · exact s23_2_paid pe
  · exact s23_3_paid pe
  · exact s23_4_paid pe
  · exact s23_5_paid pe
#print axioms paid23
def s24_0 := job24.block.steps[0]'(by decide +kernel)
theorem s24_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_0 :=
  S8FlexTree.price_substep r job24 _ s24_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J24K0End4MixedD2.paid pe)
def s24_1 := job24.block.steps[1]'(by decide +kernel)
theorem s24_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_1 :=
  S8FlexTree.price_substep r job24 _ s24_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J24K0End4MixedD2.paid pe)
def s24_2 := job24.block.steps[2]'(by decide +kernel)
theorem s24_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_2 :=
  S8FlexTree.price_substep r job24 _ s24_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J24K0End4MixedD2.paid pe)
def s24_3 := job24.block.steps[3]'(by decide +kernel)
theorem s24_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_3 :=
  S8FlexTree.price_substep r job24 _ s24_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J24K0End4MixedD2.paid pe)
def s24_4 := job24.block.steps[4]'(by decide +kernel)
theorem s24_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job24 s24_4 :=
  S8FlexTree.price_substep r job24 _ s24_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J24K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job25 _ s25_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J25K0End4MixedD2.paid pe)
def s25_1 := job25.block.steps[1]'(by decide +kernel)
theorem s25_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_1 :=
  S8FlexTree.price_substep r job25 _ s25_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J25K0End4MixedD2.paid pe)
def s25_2 := job25.block.steps[2]'(by decide +kernel)
theorem s25_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_2 :=
  S8FlexTree.price_substep r job25 _ s25_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J25K0End4MixedD2.paid pe)
def s25_3 := job25.block.steps[3]'(by decide +kernel)
theorem s25_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_3 :=
  S8FlexTree.price_substep r job25 _ s25_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J25K0End4MixedD2.paid pe)
def s25_4 := job25.block.steps[4]'(by decide +kernel)
theorem s25_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job25 s25_4 :=
  S8FlexTree.price_substep r job25 _ s25_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J25K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job26 _ s26_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J26K0End4MixedD2.paid pe)
def s26_1 := job26.block.steps[1]'(by decide +kernel)
theorem s26_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_1 :=
  S8FlexTree.price_substep r job26 _ s26_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J26K0End4MixedD2.paid pe)
def s26_2 := job26.block.steps[2]'(by decide +kernel)
theorem s26_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_2 :=
  S8FlexTree.price_substep r job26 _ s26_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J26K0End4MixedD2.paid pe)
def s26_3 := job26.block.steps[3]'(by decide +kernel)
theorem s26_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_3 :=
  S8FlexTree.price_substep r job26 _ s26_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J26K0End4MixedD2.paid pe)
def s26_4 := job26.block.steps[4]'(by decide +kernel)
theorem s26_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job26 s26_4 :=
  S8FlexTree.price_substep r job26 _ s26_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J26K0End4MixedD2.paid pe)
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
/-- plan block 27 (absolute), plan cells all; engine pair fee 0.0884253118, Lean charge ≤ 0.0884253118. -/
def b027_2 : PairBlock :=
  ⟨.square (1371925590833333333333335708073/3849963520000000000000006656000) (335298501811991003/1000000000000000000) (792415120567791999/1000000000000000000) (250069444921220767/250000000000000000),
   ⟨(123740745211/500000000000), (15552693119/62500000000), (1000000000000006369/1000000000000000000), (21/50), (116303/500000), (16644647714069331/12500000000000000), (1784095310223/50000000000000000), 4, 22011815207258, (8167853499385431/50000000000000000), 20, [((260459/1000000), (51109666132675183/1000000000000000000)), ((57283/200000), (73053007489149669/500000000000000000)), ((31237/100000), (11642629479303511/50000000000000000))]⟩,
   (79399559166666666666666803467/320830293333333333333333888000), 700, (22106327948722057/250000000000000000)⟩

theorem b027_2_check : b027_2.check r 258 = true := by decide +kernel

def b027_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (911427766900114669093/2500000000000000000000), (21/50), (1000000000000006368864141643847/1000000000000000000000000000000), (166499769573909106706948078133/125000000000000000000000000000), (76808696964431017307289/500000000000000000000000000000)⟩
theorem b027_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335298501811991003/1000000000000000000):ℚ):ℝ)*ℓ + (((792415120567791999/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1371925590833333333333335708073/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((79399559166666666666666803467/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (3302/25) b027_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (3302/25) b027_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335298501811991003/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (3302/25) b027_2_w := by decide +kernel
  have ed : ((792415120567791999/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1371925590833333333333335708073/3849963520000000000000006656000) (79399559166666666666666803467/320830293333333333333333888000) (3302/25) b027_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s27_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_0 :=
  LocalHeight.absolute pe context job27 s27_0 b027_2 (1371925590833333333333335708073/3849963520000000000000006656000) (250069444921220767/250000000000000000) ⟨(335298501811991003/1000000000000000000),(792415120567791999/1000000000000000000),(3822668533218251/100000000000000000),(293078945142911973/100000000000000000),(504752004990717/200000000000000000)⟩ ⟨(1371925590833333333333335708073/3849963520000000000000006656000),0,(41872433174754391/100000000000000000),(1000000),(6)⟩
    b027_2_check rfl (b027_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s27_1 := job27.block.steps[1]'(by decide +kernel)
theorem s27_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_1 :=
  S8FlexTree.price_substep r job27 _ s27_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J27K0End4MixedD2.paid pe)
def s27_2 := job27.block.steps[2]'(by decide +kernel)
theorem s27_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_2 :=
  S8FlexTree.price_substep r job27 _ s27_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J27K0End4MixedD2.paid pe)
def s27_3 := job27.block.steps[3]'(by decide +kernel)
theorem s27_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_3 :=
  S8FlexTree.price_substep r job27 _ s27_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J27K0End4MixedD2.paid pe)
def s27_4 := job27.block.steps[4]'(by decide +kernel)
theorem s27_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_4 :=
  S8FlexTree.price_substep r job27 _ s27_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J27K0End4MixedD2.paid pe)
def s27_5 := job27.block.steps[5]'(by decide +kernel)
theorem s27_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job27 s27_5 :=
  LocalHeight.absolute pe context job27 s27_5 b027_2 (1371925590833333333333335708073/3849963520000000000000006656000) (250069444921220767/250000000000000000) ⟨(335298501811991003/1000000000000000000),(792415120567791999/1000000000000000000),(27253372884676443/500000000000000000),(293078945142911973/100000000000000000),(143943368217897/40000000000000000)⟩ ⟨(1371925590833333333333335708073/3849963520000000000000006656000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b027_2_check rfl (b027_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
end ClosedCusp.Funded254.CheckedPoint16

namespace ClosedCusp.Funded254.CheckedPoint24
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s28_0 := job28.block.steps[0]'(by decide +kernel)
theorem s28_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_0 :=
  S8FlexTree.price_substep r job28 _ s28_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J28K0End4MixedD2.paid pe)
def s28_1 := job28.block.steps[1]'(by decide +kernel)
theorem s28_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_1 :=
  S8FlexTree.price_substep r job28 _ s28_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J28K0End4MixedD2.paid pe)
def s28_2 := job28.block.steps[2]'(by decide +kernel)
theorem s28_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_2 :=
  S8FlexTree.price_substep r job28 _ s28_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J28K0End4MixedD2.paid pe)
def s28_3 := job28.block.steps[3]'(by decide +kernel)
theorem s28_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_3 :=
  S8FlexTree.price_substep r job28 _ s28_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J28K0End4MixedD2.paid pe)
def s28_4 := job28.block.steps[4]'(by decide +kernel)
theorem s28_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job28 s28_4 :=
  S8FlexTree.price_substep r job28 _ s28_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J28K0End4MixedD2.paid pe)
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
  S8FlexTree.price_substep r job29 _ s29_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J29K0End4MixedD2.paid pe)
def s29_1 := job29.block.steps[1]'(by decide +kernel)
theorem s29_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_1 :=
  S8FlexTree.price_substep r job29 _ s29_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J29K0End4MixedD2.paid pe)
def s29_2 := job29.block.steps[2]'(by decide +kernel)
theorem s29_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_2 :=
  S8FlexTree.price_substep r job29 _ s29_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J29K0End4MixedD2.paid pe)
def s29_3 := job29.block.steps[3]'(by decide +kernel)
theorem s29_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_3 :=
  S8FlexTree.price_substep r job29 _ s29_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J29K0End4MixedD2.paid pe)
def s29_4 := job29.block.steps[4]'(by decide +kernel)
theorem s29_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job29 s29_4 :=
  S8FlexTree.price_substep r job29 _ s29_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J29K0End4MixedD2.paid pe)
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
theorem s30_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_0 :=
  S8FlexTree.price_substep r job30 _ s30_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J30K0End4MixedD2.paid pe)
def s30_1 := job30.block.steps[1]'(by decide +kernel)
theorem s30_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_1 :=
  S8FlexTree.price_substep r job30 _ s30_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J30K0End4MixedD2.paid pe)
def s30_2 := job30.block.steps[2]'(by decide +kernel)
theorem s30_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_2 :=
  S8FlexTree.price_substep r job30 _ s30_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J30K0End4MixedD2.paid pe)
def s30_3 := job30.block.steps[3]'(by decide +kernel)
theorem s30_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_3 :=
  S8FlexTree.price_substep r job30 _ s30_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J30K0End4MixedD2.paid pe)
def s30_4 := job30.block.steps[4]'(by decide +kernel)
theorem s30_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_4 :=
  S8FlexTree.price_substep r job30 _ s30_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J30K0End4MixedD2.paid pe)
def s30_5 := job30.block.steps[5]'(by decide +kernel)
/-- plan block 30 (absolute), plan cells all; engine pair fee 0.0794456019, Lean charge ≤ 0.0794456019. -/
def b030_0 : PairBlock :=
  ⟨.square (52463939551282051282051372873/148075520000000000000000256000) (335710410825483243/1000000000000000000) (206287869987903661/250000000000000000) (250069444921220767/250000000000000000),
   ⟨(251566288867/1000000000000), (252927888349/1000000000000), (500000000000001857/500000000000000000), (21/50), (114261/500000), (332871868007164401/250000000000000000), (42710664278533/1000000000000000000), 4, 12834856630619, (163357069990883899/1000000000000000000), 20, [((263523/1000000), (9286824373112987/200000000000000000)), ((71859/250000), (133293697926640393/1000000000000000000)), ((311349/1000000), (106603970329844117/500000000000000000))]⟩,
   (53806724166666666666666759353/213886862222222222222222592000), 700, (39722800932038457/500000000000000000)⟩

theorem b030_0_check : b030_0.check r 258 = true := by decide +kernel

def b030_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3424524041643601974341/10000000000000000000000), (21/50), (500000000000001856612852923503/500000000000000000000000000000), (332999495787717683987086246131/250000000000000000000000000000), (168070760772004304584623/1000000000000000000000000000000)⟩
theorem b030_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335710410825483243/1000000000000000000):ℚ):ℝ)*ℓ + (((206287869987903661/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((52463939551282051282051372873/148075520000000000000000256000):ℚ)*ℓ)) (Real.exp (((53806724166666666666666759353/213886862222222222222222592000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (3302/25) b030_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (3302/25) b030_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335710410825483243/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (3302/25) b030_0_w := by decide +kernel
  have ed : ((206287869987903661/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (52463939551282051282051372873/148075520000000000000000256000) (53806724166666666666666759353/213886862222222222222222592000) (3302/25) b030_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s30_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job30 s30_5 :=
  LocalHeight.absolute pe context job30 s30_5 b030_0 (52463939551282051282051372873/148075520000000000000000256000) (250069444921220767/250000000000000000) ⟨(335710410825483243/1000000000000000000),(206287869987903661/250000000000000000),(27253372884676443/500000000000000000),(182822889297461909/62500000000000000),(448088954086023/125000000000000000)⟩ ⟨(52463939551282051282051372873/148075520000000000000000256000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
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
  S8FlexTree.price_substep r job31 _ s31_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J31K0End4MixedD2.paid pe)
def s31_1 := job31.block.steps[1]'(by decide +kernel)
theorem s31_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_1 :=
  S8FlexTree.price_substep r job31 _ s31_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J31K0End4MixedD2.paid pe)
def s31_2 := job31.block.steps[2]'(by decide +kernel)
theorem s31_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_2 :=
  S8FlexTree.price_substep r job31 _ s31_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J31K0End4MixedD2.paid pe)
def s31_3 := job31.block.steps[3]'(by decide +kernel)
theorem s31_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_3 :=
  S8FlexTree.price_substep r job31 _ s31_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J31K0End4MixedD2.paid pe)
def s31_4 := job31.block.steps[4]'(by decide +kernel)
theorem s31_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job31 s31_4 :=
  S8FlexTree.price_substep r job31 _ s31_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J31K0End4MixedD2.paid pe)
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
def s32_0 := job32.block.steps[0]'(by decide +kernel)
theorem s32_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_0 :=
  S8FlexTree.price_substep r job32 _ s32_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J32K0End4MixedD2.paid pe)
def s32_1 := job32.block.steps[1]'(by decide +kernel)
theorem s32_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_1 :=
  S8FlexTree.price_substep r job32 _ s32_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J32K0End4MixedD2.paid pe)
def s32_2 := job32.block.steps[2]'(by decide +kernel)
theorem s32_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_2 :=
  S8FlexTree.price_substep r job32 _ s32_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J32K0End4MixedD2.paid pe)
def s32_3 := job32.block.steps[3]'(by decide +kernel)
theorem s32_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_3 :=
  S8FlexTree.price_substep r job32 _ s32_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J32K0End4MixedD2.paid pe)
def s32_4 := job32.block.steps[4]'(by decide +kernel)
theorem s32_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_4 :=
  S8FlexTree.price_substep r job32 _ s32_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J32K0End4MixedD2.paid pe)
def s32_5 := job32.block.steps[5]'(by decide +kernel)
/-- plan block 32 (absolute), plan cells all; engine pair fee 0.0738157256, Lean charge ≤ 0.0738157256. -/
def b032_1 : PairBlock :=
  ⟨.square (7077189166666666666666678919/20051893333333333333333368000) (335889434265844411/1000000000000000000) (105848172525737347/125000000000000000) (250069444921220767/250000000000000000),
   ⟨(25428948783/100000000000), (255651087313/1000000000000), (31250000000000081/31250000000000000), (21/50), (112899/500000), (332855541890389791/250000000000000000), (48152703203403/1000000000000000000), 4, 8956492820457, (16335706999418189/100000000000000000), 20, [((53113/200000), (43386297908872073/1000000000000000000)), ((288117/1000000), (12489331373714989/100000000000000000)), ((77667/250000), (801005935808633/4000000000000000))]⟩,
   (489502625833333333333334176427/1924981760000000000000003328000), 700, (73815725612296651/1000000000000000000)⟩

theorem b032_1_check : b032_1.check r 258 = true := by decide +kernel

def b032_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3278351837126645290553/10000000000000000000000), (21/50), (8000000000000020731667951049/8000000000000000000000000000), (41624933079689277658609144143/31250000000000000000000000000), (22306770240780463618619/125000000000000000000000000000)⟩
theorem b032_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335889434265844411/1000000000000000000):ℚ):ℝ)*ℓ + (((105848172525737347/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7077189166666666666666678919/20051893333333333333333368000):ℚ)*ℓ)) (Real.exp (((489502625833333333333334176427/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (3302/25) b032_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (3302/25) b032_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335889434265844411/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (3302/25) b032_1_w := by decide +kernel
  have ed : ((105848172525737347/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (7077189166666666666666678919/20051893333333333333333368000) (489502625833333333333334176427/1924981760000000000000003328000) (3302/25) b032_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s32_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job32 s32_5 :=
  LocalHeight.absolute pe context job32 s32_5 b032_1 (7077189166666666666666678919/20051893333333333333333368000) (250069444921220767/250000000000000000) ⟨(335889434265844411/1000000000000000000),(105848172525737347/125000000000000000),(27253372884676443/500000000000000000),(2922257502875167489/1000000000000000000),(3577534981405363/1000000000000000000)⟩ ⟨(7077189166666666666666678919/20051893333333333333333368000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b032_1_check rfl (b032_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid32 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job32.block.steps, PrimeHeightJob r job32 s := by
  intro s hs
  change s∈[s32_0,s32_1,s32_2,s32_3,s32_4,s32_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s32_0_paid pe
  · exact s32_1_paid pe
  · exact s32_2_paid pe
  · exact s32_3_paid pe
  · exact s32_4_paid pe
  · exact s32_5_paid pe
#print axioms paid32
def s33_0 := job33.block.steps[0]'(by decide +kernel)
theorem s33_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_0 :=
  S8FlexTree.price_substep r job33 _ s33_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J33K0End4MixedD2.paid pe)
def s33_1 := job33.block.steps[1]'(by decide +kernel)
theorem s33_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_1 :=
  S8FlexTree.price_substep r job33 _ s33_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J33K0End4MixedD2.paid pe)
def s33_2 := job33.block.steps[2]'(by decide +kernel)
theorem s33_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_2 :=
  S8FlexTree.price_substep r job33 _ s33_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J33K0End4MixedD2.paid pe)
def s33_3 := job33.block.steps[3]'(by decide +kernel)
theorem s33_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_3 :=
  S8FlexTree.price_substep r job33 _ s33_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J33K0End4MixedD2.paid pe)
def s33_4 := job33.block.steps[4]'(by decide +kernel)
theorem s33_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job33 s33_4 :=
  S8FlexTree.price_substep r job33 _ s33_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J33K0End4MixedD2.paid pe)
theorem paid33 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job33.block.steps, PrimeHeightJob r job33 s := by
  intro s hs
  change s∈[s33_0,s33_1,s33_2,s33_3,s33_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s33_0_paid pe
  · exact s33_1_paid pe
  · exact s33_2_paid pe
  · exact s33_3_paid pe
  · exact s33_4_paid pe
#print axioms paid33
def s34_0 := job34.block.steps[0]'(by decide +kernel)
theorem s34_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_0 :=
  S8FlexTree.price_substep r job34 _ s34_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J34K0End4MixedD2.paid pe)
def s34_1 := job34.block.steps[1]'(by decide +kernel)
theorem s34_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_1 :=
  S8FlexTree.price_substep r job34 _ s34_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J34K0End4MixedD2.paid pe)
def s34_2 := job34.block.steps[2]'(by decide +kernel)
theorem s34_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_2 :=
  S8FlexTree.price_substep r job34 _ s34_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J34K0End4MixedD2.paid pe)
def s34_3 := job34.block.steps[3]'(by decide +kernel)
theorem s34_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_3 :=
  S8FlexTree.price_substep r job34 _ s34_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J34K0End4MixedD2.paid pe)
def s34_4 := job34.block.steps[4]'(by decide +kernel)
theorem s34_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_4 :=
  S8FlexTree.price_substep r job34 _ s34_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J34K0End4MixedD2.paid pe)
def s34_5 := job34.block.steps[5]'(by decide +kernel)
/-- plan block 34 (absolute), plan cells all; engine pair fee 0.0684672355, Lean charge ≤ 0.0684672355. -/
def b034_2 : PairBlock :=
  ⟨.square (676789105833333333333334505099/1924981760000000000000003328000) (41999194653239937/125000000000000000) (868271535349395031/1000000000000000000) (250069444921220767/250000000000000000),
   ⟨(257012686793/1000000000000), (64593571569/250000000000), (1000000000000001809/1000000000000000000), (21/50), (8923/40000), (83209285682217807/62500000000000000), (13571439260731/250000000000000000), 4, 6250896441301, (510490843746581/3125000000000000), 20, [((33451/125000), (40397774543317001/1000000000000000000)), ((288797/1000000), (116598570522966143/1000000000000000000)), ((309987/1000000), (187404912485887061/1000000000000000000))]⟩,
   (494744734166666666666667518677/1924981760000000000000003328000), 700, (34233617752465721/500000000000000000)⟩

theorem b034_2_check : b034_2.check r 258 = true := by decide +kernel

def b034_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3133177705770783877141/10000000000000000000000), (21/50), (1000000000000001808577678144873/1000000000000000000000000000000), (166499715781426562365443056619/125000000000000000000000000000), (94739524479211518981127/500000000000000000000000000000)⟩
theorem b034_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((41999194653239937/125000000000000000):ℚ):ℝ)*ℓ + (((868271535349395031/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((676789105833333333333334505099/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((494744734166666666666667518677/1924981760000000000000003328000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3302/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (3302/25) b034_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (3302/25) b034_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((41999194653239937/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (3302/25) b034_2_w := by decide +kernel
  have ed : ((868271535349395031/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (676789105833333333333334505099/1924981760000000000000003328000) (494744734166666666666667518677/1924981760000000000000003328000) (3302/25) b034_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s34_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job34 s34_5 :=
  LocalHeight.absolute pe context job34 s34_5 b034_2 (676789105833333333333334505099/1924981760000000000000003328000) (250069444921220767/250000000000000000) ⟨(41999194653239937/125000000000000000),(868271535349395031/1000000000000000000),(27253372884676443/500000000000000000),(584000486908603971/200000000000000000),(714392928217797/200000000000000000)⟩ ⟨(676789105833333333333334505099/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b034_2_check rfl (b034_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid34 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job34.block.steps, PrimeHeightJob r job34 s := by
  intro s hs
  change s∈[s34_0,s34_1,s34_2,s34_3,s34_4,s34_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s34_0_paid pe
  · exact s34_1_paid pe
  · exact s34_2_paid pe
  · exact s34_3_paid pe
  · exact s34_4_paid pe
  · exact s34_5_paid pe
#print axioms paid34
def s35_0 := job35.block.steps[0]'(by decide +kernel)
theorem s35_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_0 :=
  S8FlexTree.price_substep r job35 _ s35_0 context.adm context.deg (by decide +kernel) (GroupedCoupon254J35K0End4MixedD2.paid pe)
def s35_1 := job35.block.steps[1]'(by decide +kernel)
theorem s35_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_1 :=
  S8FlexTree.price_substep r job35 _ s35_1 context.adm context.deg (by decide +kernel) (GroupedCoupon254J35K0End4MixedD2.paid pe)
def s35_2 := job35.block.steps[2]'(by decide +kernel)
theorem s35_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_2 :=
  S8FlexTree.price_substep r job35 _ s35_2 context.adm context.deg (by decide +kernel) (GroupedCoupon254J35K0End4MixedD2.paid pe)
def s35_3 := job35.block.steps[3]'(by decide +kernel)
theorem s35_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_3 :=
  S8FlexTree.price_substep r job35 _ s35_3 context.adm context.deg (by decide +kernel) (GroupedCoupon254J35K0End4MixedD2.paid pe)
def s35_4 := job35.block.steps[4]'(by decide +kernel)
theorem s35_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job35 s35_4 :=
  S8FlexTree.price_substep r job35 _ s35_4 context.adm context.deg (by decide +kernel) (GroupedCoupon254J35K0End4MixedD2.paid pe)
theorem paid35 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job35.block.steps, PrimeHeightJob r job35 s := by
  intro s hs
  change s∈[s35_0,s35_1,s35_2,s35_3,s35_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s35_0_paid pe
  · exact s35_1_paid pe
  · exact s35_2_paid pe
  · exact s35_3_paid pe
  · exact s35_4_paid pe
#print axioms paid35
end
end ClosedCusp.Funded254.CheckedPoint24
