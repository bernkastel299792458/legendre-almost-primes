import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices000
import S8.RealRows.ActualCoupon250J4K4End7MixedD2
import S8.RealRows.Dyadic250Prices001
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s4_0 := job4.block.steps[0]'(by decide +kernel)
theorem s4_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_0 :=
  S8FlexTree.price_substep r job4 _ s4_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ4K0End3D2.paid pe)
def s4_1 := job4.block.steps[1]'(by decide +kernel)
theorem s4_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_1 :=
  S8FlexTree.price_substep r job4 _ s4_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ4K0End3D2.paid pe)
def s4_2 := job4.block.steps[2]'(by decide +kernel)
theorem s4_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_2 :=
  S8FlexTree.price_substep r job4 _ s4_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ4K0End3D2.paid pe)
def s4_3 := job4.block.steps[3]'(by decide +kernel)
theorem s4_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_3 :=
  S8FlexTree.price_substep r job4 _ s4_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ4K0End3D2.paid pe)
def s4_4 := job4.block.steps[4]'(by decide +kernel)
theorem s4_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_4 :=
  S8FlexTree.price_substep r job4 _ s4_4 context.adm context.deg (by decide +kernel) (ActualCoupon250J4K4End7MixedD2.paid pe)
def s4_5 := job4.block.steps[5]'(by decide +kernel)
theorem s4_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_5 :=
  S8FlexTree.price_substep r job4 _ s4_5 context.adm context.deg (by decide +kernel) (ActualCoupon250J4K4End7MixedD2.paid pe)
def s4_6 := job4.block.steps[6]'(by decide +kernel)
theorem s4_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_6 :=
  S8FlexTree.price_substep r job4 _ s4_6 context.adm context.deg (by decide +kernel) (ActualCoupon250J4K4End7MixedD2.paid pe)
def s4_7 := job4.block.steps[7]'(by decide +kernel)
theorem s4_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_7 :=
  S8FlexTree.price_substep r job4 _ s4_7 context.adm context.deg (by decide +kernel) (ActualCoupon250J4K4End7MixedD2.paid pe)
def s4_8 := job4.block.steps[8]'(by decide +kernel)
theorem s4_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job4 s4_8 :=
  S8FlexTree.price_substep r job4 _ s4_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ4K8End8D2.paid pe)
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
  S8FlexTree.price_substep r job5 _ s5_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K0End3D2.paid pe)
def s5_1 := job5.block.steps[1]'(by decide +kernel)
theorem s5_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_1 :=
  S8FlexTree.price_substep r job5 _ s5_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K0End3D2.paid pe)
def s5_2 := job5.block.steps[2]'(by decide +kernel)
theorem s5_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_2 :=
  S8FlexTree.price_substep r job5 _ s5_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K0End3D2.paid pe)
def s5_3 := job5.block.steps[3]'(by decide +kernel)
theorem s5_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_3 :=
  S8FlexTree.price_substep r job5 _ s5_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K0End3D2.paid pe)
def s5_4 := job5.block.steps[4]'(by decide +kernel)
theorem s5_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_4 :=
  S8FlexTree.price_substep r job5 _ s5_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K4End7D2.paid pe)
def s5_5 := job5.block.steps[5]'(by decide +kernel)
theorem s5_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_5 :=
  S8FlexTree.price_substep r job5 _ s5_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K4End7D2.paid pe)
def s5_6 := job5.block.steps[6]'(by decide +kernel)
theorem s5_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_6 :=
  S8FlexTree.price_substep r job5 _ s5_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K4End7D2.paid pe)
def s5_7 := job5.block.steps[7]'(by decide +kernel)
theorem s5_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_7 :=
  S8FlexTree.price_substep r job5 _ s5_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K4End7D2.paid pe)
def s5_8 := job5.block.steps[8]'(by decide +kernel)
theorem s5_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_8 :=
  S8FlexTree.price_substep r job5 _ s5_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K8End9D2.paid pe)
def s5_9 := job5.block.steps[9]'(by decide +kernel)
theorem s5_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job5 s5_9 :=
  S8FlexTree.price_substep r job5 _ s5_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ5K8End9D2.paid pe)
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
/-- plan block 6 (absolute), plan cells all; engine pair fee 0.189582804, Lean charge ≤ 0.189582804. -/
def b006_0 : PairBlock :=
  ⟨.square (44621453166666666666666743839/120311360000000000000000208000) (160158802228598467/500000000000000000) (60704207373751619/125000000000000000) (100031602664659041/100000000000000000),
   ⟨(104678352467/500000000000), (212079903899/1000000000000), (1000000000001513841/1000000000000000000), (21/50), (5401/20000), (332975172393982119/250000000000000000), (8275868672627/1000000000000000000), 5, 1764246355399194, (163389749566480313/1000000000000000000), 20, [((282331/1000000), (11961624885806379/40000000000000000)), ((30689/100000), (191224928924723731/500000000000000000)), ((6629/20000), (459437449345576067/1000000000000000000))]⟩,
   (201503919166666666666667014651/962490880000000000000001664000), 700, (94791401818346529/500000000000000000)⟩

theorem b006_0_check : b006_0.check r 254 = true := by decide +kernel

def b006_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2859237333028927234657/5000000000000000000000), (21/50), (1000000000001513840007997522447/1000000000000000000000000000000), (41624960715324685171438605177/31250000000000000000000000000), (13094891771609520464941/125000000000000000000000000000)⟩
theorem b006_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((160158802228598467/500000000000000000):ℚ):ℝ)*ℓ + (((60704207373751619/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((44621453166666666666666743839/120311360000000000000000208000):ℚ)*ℓ)) (Real.exp (((201503919166666666666667014651/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (44621453166666666666666743839/120311360000000000000000208000) (201503919166666666666667014651/962490880000000000000001664000) (130) b006_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (44621453166666666666666743839/120311360000000000000000208000) (201503919166666666666667014651/962490880000000000000001664000) (130) b006_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((160158802228598467/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (44621453166666666666666743839/120311360000000000000000208000) (201503919166666666666667014651/962490880000000000000001664000) (130) b006_0_w := by decide +kernel
  have ed : ((60704207373751619/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (44621453166666666666666743839/120311360000000000000000208000) (201503919166666666666667014651/962490880000000000000001664000) (130) b006_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s6_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_0 :=
  LocalHeight.absolute pe context job6 s6_0 b006_0 (44621453166666666666666743839/120311360000000000000000208000) (100031602664659041/100000000000000000) ⟨(160158802228598467/500000000000000000),(60704207373751619/125000000000000000),(146047061698043/40000000000000000),(617294583791014497/200000000000000000),(54347607013261/200000000000000000)⟩ ⟨(44621453166666666666666743839/120311360000000000000000208000),0,(129408050170575209/1000000000000000000),(1000000),(6)⟩
    b006_0_check rfl (b006_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s6_1 := job6.block.steps[1]'(by decide +kernel)
theorem s6_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_1 :=
  S8FlexTree.price_substep r job6 _ s6_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K0End3D2.paid pe)
def s6_2 := job6.block.steps[2]'(by decide +kernel)
theorem s6_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_2 :=
  S8FlexTree.price_substep r job6 _ s6_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K0End3D2.paid pe)
def s6_3 := job6.block.steps[3]'(by decide +kernel)
theorem s6_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_3 :=
  S8FlexTree.price_substep r job6 _ s6_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K0End3D2.paid pe)
def s6_4 := job6.block.steps[4]'(by decide +kernel)
theorem s6_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_4 :=
  S8FlexTree.price_substep r job6 _ s6_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K4End7D2.paid pe)
def s6_5 := job6.block.steps[5]'(by decide +kernel)
theorem s6_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_5 :=
  S8FlexTree.price_substep r job6 _ s6_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K4End7D2.paid pe)
def s6_6 := job6.block.steps[6]'(by decide +kernel)
theorem s6_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_6 :=
  S8FlexTree.price_substep r job6 _ s6_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K4End7D2.paid pe)
def s6_7 := job6.block.steps[7]'(by decide +kernel)
theorem s6_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_7 :=
  S8FlexTree.price_substep r job6 _ s6_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K4End7D2.paid pe)
def s6_8 := job6.block.steps[8]'(by decide +kernel)
theorem s6_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_8 :=
  S8FlexTree.price_substep r job6 _ s6_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K8End9D2.paid pe)
def s6_9 := job6.block.steps[9]'(by decide +kernel)
theorem s6_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job6 s6_9 :=
  S8FlexTree.price_substep r job6 _ s6_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ6K8End9D2.paid pe)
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
/-- plan block 7 (absolute), plan cells all; engine pair fee 0.181260527, Lean charge ≤ 0.181260527. -/
def b007_1 : PairBlock :=
  ⟨.square (79035799611111111111111247811/213886862222222222222222592000) (321784685126398389/1000000000000000000) (510205095057822767/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(106039951949/500000000000), (107401551431/500000000000), (100000000000106251/100000000000000000), (21/50), (267327/1000000), (332972062975652601/250000000000000000), (9312341449133/1000000000000000000), 5, 1238292735968122, (40847437391625963/250000000000000000), 20, [((139917/500000), (13861673068838229/50000000000000000)), ((19053/62500), (2267813643052417/6250000000000000)), ((329861/1000000), (441708244764227877/1000000000000000000))]⟩,
   (12757810833333333333333355361/60155680000000000000000104000), 700, (1812605269727383/10000000000000000)⟩

theorem b007_1_check : b007_1.check r 254 = true := by decide +kernel

def b007_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (694057356975349217579/1250000000000000000000), (21/50), (250000000000265627387273430161/250000000000000000000000000000), (10406239581919723861403263779/7812500000000000000000000000), (3472693425379532245407/31250000000000000000000000000)⟩
theorem b007_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((321784685126398389/1000000000000000000):ℚ):ℝ)*ℓ + (((510205095057822767/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((79035799611111111111111247811/213886862222222222222222592000):ℚ)*ℓ)) (Real.exp (((12757810833333333333333355361/60155680000000000000000104000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (130) b007_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (130) b007_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((321784685126398389/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (130) b007_1_w := by decide +kernel
  have ed : ((510205095057822767/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (79035799611111111111111247811/213886862222222222222222592000) (12757810833333333333333355361/60155680000000000000000104000) (130) b007_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s7_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_0 :=
  LocalHeight.absolute pe context job7 s7_0 b007_1 (79035799611111111111111247811/213886862222222222222222592000) (100031602664659041/100000000000000000) ⟨(321784685126398389/1000000000000000000),(510205095057822767/1000000000000000000),(909272937245953/250000000000000000),(614160953315802161/200000000000000000),(13397204677247/50000000000000000)⟩ ⟨(79035799611111111111111247811/213886862222222222222222592000),0,(64579103239069821/500000000000000000),(1000000),(6)⟩
    b007_1_check rfl (b007_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s7_1 := job7.block.steps[1]'(by decide +kernel)
theorem s7_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_1 :=
  S8FlexTree.price_substep r job7 _ s7_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K0End3D2.paid pe)
def s7_2 := job7.block.steps[2]'(by decide +kernel)
theorem s7_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_2 :=
  S8FlexTree.price_substep r job7 _ s7_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K0End3D2.paid pe)
def s7_3 := job7.block.steps[3]'(by decide +kernel)
theorem s7_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_3 :=
  S8FlexTree.price_substep r job7 _ s7_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K0End3D2.paid pe)
def s7_4 := job7.block.steps[4]'(by decide +kernel)
theorem s7_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_4 :=
  S8FlexTree.price_substep r job7 _ s7_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K4End7D2.paid pe)
def s7_5 := job7.block.steps[5]'(by decide +kernel)
theorem s7_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_5 :=
  S8FlexTree.price_substep r job7 _ s7_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K4End7D2.paid pe)
def s7_6 := job7.block.steps[6]'(by decide +kernel)
theorem s7_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_6 :=
  S8FlexTree.price_substep r job7 _ s7_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K4End7D2.paid pe)
def s7_7 := job7.block.steps[7]'(by decide +kernel)
theorem s7_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_7 :=
  S8FlexTree.price_substep r job7 _ s7_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K4End7D2.paid pe)
def s7_8 := job7.block.steps[8]'(by decide +kernel)
theorem s7_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_8 :=
  S8FlexTree.price_substep r job7 _ s7_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K8End9D2.paid pe)
def s7_9 := job7.block.steps[9]'(by decide +kernel)
theorem s7_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job7 s7_9 :=
  S8FlexTree.price_substep r job7 _ s7_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ7K8End9D2.paid pe)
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
end
end ClosedCusp.Dyadic250.Exec
