import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices002
import S8.RealRows.Dyadic250Prices003
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s12_0 := job12.block.steps[0]'(by decide +kernel)
theorem s12_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_0 :=
  S8FlexTree.price_substep r job12 _ s12_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K0End3D2.paid pe)
def s12_1 := job12.block.steps[1]'(by decide +kernel)
theorem s12_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_1 :=
  S8FlexTree.price_substep r job12 _ s12_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K0End3D2.paid pe)
def s12_2 := job12.block.steps[2]'(by decide +kernel)
theorem s12_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_2 :=
  S8FlexTree.price_substep r job12 _ s12_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K0End3D2.paid pe)
def s12_3 := job12.block.steps[3]'(by decide +kernel)
theorem s12_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_3 :=
  S8FlexTree.price_substep r job12 _ s12_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K0End3D2.paid pe)
def s12_4 := job12.block.steps[4]'(by decide +kernel)
theorem s12_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_4 :=
  S8FlexTree.price_substep r job12 _ s12_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K4End7D2.paid pe)
def s12_5 := job12.block.steps[5]'(by decide +kernel)
theorem s12_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_5 :=
  S8FlexTree.price_substep r job12 _ s12_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K4End7D2.paid pe)
def s12_6 := job12.block.steps[6]'(by decide +kernel)
theorem s12_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_6 :=
  S8FlexTree.price_substep r job12 _ s12_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K4End7D2.paid pe)
def s12_7 := job12.block.steps[7]'(by decide +kernel)
theorem s12_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_7 :=
  S8FlexTree.price_substep r job12 _ s12_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K4End7D2.paid pe)
def s12_8 := job12.block.steps[8]'(by decide +kernel)
theorem s12_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_8 :=
  S8FlexTree.price_substep r job12 _ s12_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K8End9D2.paid pe)
def s12_9 := job12.block.steps[9]'(by decide +kernel)
theorem s12_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job12 s12_9 :=
  S8FlexTree.price_substep r job12 _ s12_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ12K8End9D2.paid pe)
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
  S8FlexTree.price_substep r job13 _ s13_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ13K0End3D2.paid pe)
def s13_1 := job13.block.steps[1]'(by decide +kernel)
theorem s13_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_1 :=
  S8FlexTree.price_substep r job13 _ s13_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ13K0End3D2.paid pe)
def s13_2 := job13.block.steps[2]'(by decide +kernel)
theorem s13_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_2 :=
  S8FlexTree.price_substep r job13 _ s13_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ13K0End3D2.paid pe)
def s13_3 := job13.block.steps[3]'(by decide +kernel)
theorem s13_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_3 :=
  S8FlexTree.price_substep r job13 _ s13_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ13K0End3D2.paid pe)
def s13_4 := job13.block.steps[4]'(by decide +kernel)
theorem s13_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job13 s13_4 :=
  S8FlexTree.price_substep r job13 _ s13_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ13K4End4D2.paid pe)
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
  S8FlexTree.price_substep r job14 _ s14_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ14K0End3D2.paid pe)
def s14_1 := job14.block.steps[1]'(by decide +kernel)
theorem s14_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_1 :=
  S8FlexTree.price_substep r job14 _ s14_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ14K0End3D2.paid pe)
def s14_2 := job14.block.steps[2]'(by decide +kernel)
theorem s14_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_2 :=
  S8FlexTree.price_substep r job14 _ s14_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ14K0End3D2.paid pe)
def s14_3 := job14.block.steps[3]'(by decide +kernel)
theorem s14_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_3 :=
  S8FlexTree.price_substep r job14 _ s14_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ14K0End3D2.paid pe)
def s14_4 := job14.block.steps[4]'(by decide +kernel)
theorem s14_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job14 s14_4 :=
  S8FlexTree.price_substep r job14 _ s14_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ14K4End4D2.paid pe)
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
  S8FlexTree.price_substep r job15 _ s15_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ15K0End3D2.paid pe)
def s15_1 := job15.block.steps[1]'(by decide +kernel)
theorem s15_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_1 :=
  S8FlexTree.price_substep r job15 _ s15_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ15K0End3D2.paid pe)
def s15_2 := job15.block.steps[2]'(by decide +kernel)
theorem s15_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_2 :=
  S8FlexTree.price_substep r job15 _ s15_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ15K0End3D2.paid pe)
def s15_3 := job15.block.steps[3]'(by decide +kernel)
theorem s15_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_3 :=
  S8FlexTree.price_substep r job15 _ s15_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ15K0End3D2.paid pe)
def s15_4 := job15.block.steps[4]'(by decide +kernel)
theorem s15_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_4 :=
  S8FlexTree.price_substep r job15 _ s15_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ15K4End5D2.paid pe)
def s15_5 := job15.block.steps[5]'(by decide +kernel)
/-- plan block 15 (absolute), plan cells all; engine pair fee 0.126336256, Lean charge ≤ 0.126336256. -/
def b015_0 : PairBlock :=
  ⟨.square (1395974464833333333333335748773/3849963520000000000000006656000) (330785750620408517/1000000000000000000) (665604112218523809/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(231142296641/1000000000000), (58125974031/250000000000), (1000000000000089147/1000000000000000000), (21/50), (124473/500000), (66587608324280967/50000000000000000), (4130558573011/200000000000000000), 4, 113517712733488, (81678534992064407/500000000000000000), 20, [((263041/1000000), (64638194959448337/500000000000000000)), ((9101/31250), (57771669187522551/250000000000000000)), ((159711/500000), (323479588912400641/1000000000000000000))]⟩,
   (74157450833333333333333461217/320830293333333333333333888000), 700, (126336256092843029/1000000000000000000)⟩

theorem b015_0_check : b015_0.check r 254 = true := by decide +kernel

def b015_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (4502507949099070349483/10000000000000000000000), (21/50), (500000000000044573105030703787/500000000000000000000000000000), (332999549903258115942703345731/250000000000000000000000000000), (150032247294685765551423/1000000000000000000000000000000)⟩
theorem b015_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((330785750620408517/1000000000000000000):ℚ):ℝ)*ℓ + (((665604112218523809/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1395974464833333333333335748773/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((74157450833333333333333461217/320830293333333333333333888000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (130) b015_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (130) b015_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((330785750620408517/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (130) b015_0_w := by decide +kernel
  have ed : ((665604112218523809/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1395974464833333333333335748773/3849963520000000000000006656000) (74157450833333333333333461217/320830293333333333333333888000) (130) b015_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s15_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job15 s15_5 :=
  LocalHeight.absolute pe context job15 s15_5 b015_0 (1395974464833333333333335748773/3849963520000000000000006656000) (100031602664659041/100000000000000000) ⟨(330785750620408517/1000000000000000000),(665604112218523809/1000000000000000000),(20051911173703419/1000000000000000000),(2977740036862821093/1000000000000000000),(1388900608283521/1000000000000000000)⟩ ⟨(1395974464833333333333335748773/3849963520000000000000006656000),0,(303265329856316721/1000000000000000000),(1000000),(6)⟩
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
end
end ClosedCusp.Dyadic250.Exec
