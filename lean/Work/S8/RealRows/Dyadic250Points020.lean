import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices004
import S8.RealRows.Dyadic250Prices005
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s20_0 := job20.block.steps[0]'(by decide +kernel)
theorem s20_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_0 :=
  S8FlexTree.price_substep r job20 _ s20_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ20K0End3D2.paid pe)
def s20_1 := job20.block.steps[1]'(by decide +kernel)
theorem s20_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_1 :=
  S8FlexTree.price_substep r job20 _ s20_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ20K0End3D2.paid pe)
def s20_2 := job20.block.steps[2]'(by decide +kernel)
theorem s20_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_2 :=
  S8FlexTree.price_substep r job20 _ s20_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ20K0End3D2.paid pe)
def s20_3 := job20.block.steps[3]'(by decide +kernel)
theorem s20_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_3 :=
  S8FlexTree.price_substep r job20 _ s20_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ20K0End3D2.paid pe)
def s20_4 := job20.block.steps[4]'(by decide +kernel)
theorem s20_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job20 s20_4 :=
  S8FlexTree.price_substep r job20 _ s20_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ20K4End4D2.paid pe)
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
  S8FlexTree.price_substep r job21 _ s21_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ21K0End3D2.paid pe)
def s21_1 := job21.block.steps[1]'(by decide +kernel)
theorem s21_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_1 :=
  S8FlexTree.price_substep r job21 _ s21_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ21K0End3D2.paid pe)
def s21_2 := job21.block.steps[2]'(by decide +kernel)
theorem s21_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_2 :=
  S8FlexTree.price_substep r job21 _ s21_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ21K0End3D2.paid pe)
def s21_3 := job21.block.steps[3]'(by decide +kernel)
theorem s21_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_3 :=
  S8FlexTree.price_substep r job21 _ s21_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ21K0End3D2.paid pe)
def s21_4 := job21.block.steps[4]'(by decide +kernel)
theorem s21_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_4 :=
  S8FlexTree.price_substep r job21 _ s21_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ21K4End5D2.paid pe)
def s21_5 := job21.block.steps[5]'(by decide +kernel)
/-- plan block 21 (absolute), plan cells all; engine pair fee 0.103840926, Lean charge ≤ 0.103840926. -/
def b021_0 : PairBlock :=
  ⟨.square (1380248139833333333333335722023/3849963520000000000000006656000) (332800343024493421/1000000000000000000) (22930629472177527/31250000000000000) (100031602664659041/100000000000000000),
   ⟨(239311893531/1000000000000), (120336746507/500000000000), (1000000000000030823/1000000000000000000), (21/50), (30097/125000), (166455860768092119/125000000000000000), (14713077302627/500000000000000000), 4, 39246367181965, (163357069985758441/1000000000000000000), 20, [((255553/1000000), (32831064755176533/500000000000000000)), ((57021/200000), (175089838450242231/1000000000000000000)), ((9833/31250), (68428070894269347/250000000000000000))]⟩,
   (12796417500000000000000022057/53471715555555555555555648000), 700, (103840926371078043/1000000000000000000)⟩

theorem b021_0_check : b021_0.check r 254 = true := by decide +kernel

def b021_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2020936027529561166169/5000000000000000000000), (21/50), (125000000000003852755837107759/125000000000000000000000000000), (41624932843284019975516486371/31250000000000000000000000000), (22385571993341494504543/125000000000000000000000000000)⟩
theorem b021_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((332800343024493421/1000000000000000000):ℚ):ℝ)*ℓ + (((22930629472177527/31250000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1380248139833333333333335722023/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((12796417500000000000000022057/53471715555555555555555648000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (130) b021_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (130) b021_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((332800343024493421/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (130) b021_0_w := by decide +kernel
  have ed : ((22930629472177527/31250000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1380248139833333333333335722023/3849963520000000000000006656000) (12796417500000000000000022057/53471715555555555555555648000) (130) b021_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s21_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job21 s21_5 :=
  LocalHeight.absolute pe context job21 s21_5 b021_0 (1380248139833333333333335722023/3849963520000000000000006656000) (100031602664659041/100000000000000000) ⟨(332800343024493421/1000000000000000000),(22930629472177527/31250000000000000),(20051911173703419/1000000000000000000),(2955467752355241569/1000000000000000000),(1368139625528199/1000000000000000000)⟩ ⟨(1380248139833333333333335722023/3849963520000000000000006656000),0,(303265329856316721/1000000000000000000),(1000000),(6)⟩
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
  S8FlexTree.price_substep r job22 _ s22_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ22K0End3D2.paid pe)
def s22_1 := job22.block.steps[1]'(by decide +kernel)
theorem s22_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_1 :=
  S8FlexTree.price_substep r job22 _ s22_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ22K0End3D2.paid pe)
def s22_2 := job22.block.steps[2]'(by decide +kernel)
theorem s22_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_2 :=
  S8FlexTree.price_substep r job22 _ s22_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ22K0End3D2.paid pe)
def s22_3 := job22.block.steps[3]'(by decide +kernel)
theorem s22_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_3 :=
  S8FlexTree.price_substep r job22 _ s22_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ22K0End3D2.paid pe)
def s22_4 := job22.block.steps[4]'(by decide +kernel)
theorem s22_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job22 s22_4 :=
  S8FlexTree.price_substep r job22 _ s22_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ22K4End4D2.paid pe)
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
/-- plan block 23 (absolute), plan cells all; engine pair fee 0.101957727, Lean charge ≤ 0.101957727. -/
def b023_1 : PairBlock :=
  ⟨.square (460803269166666666666667464191/1283321173333333333333335552000) (334474222860939759/1000000000000000000) (374105524626308813/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(48407018499/200000000000), (243396691977/1000000000000), (1000000000000021633/1000000000000000000), (21/50), (238053/1000000), (332900665509546279/250000000000000000), (33111496817907/1000000000000000000), 4, 27546318146463, (32671413997363273/200000000000000000), 20, [((128187/500000), (57554589894989851/1000000000000000000)), ((285053/1000000), (5112262560561757/31250000000000000)), ((78433/250000), (4054006130135783/15625000000000000))]⟩,
   (232956569166666666666667068151/962490880000000000000001664000), 700, (101957726971588287/1000000000000000000)⟩

theorem b023_1_check : b023_1.check r 254 = true := by decide +kernel

def b023_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (3944370936857854950267/10000000000000000000000), (21/50), (1000000000000021632879805681947/1000000000000000000000000000000), (83249868915071277715793804997/62500000000000000000000000000), (43694976240761402065001/250000000000000000000000000000)⟩
theorem b023_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((334474222860939759/1000000000000000000):ℚ):ℝ)*ℓ + (((374105524626308813/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((460803269166666666666667464191/1283321173333333333333335552000):ℚ)*ℓ)) (Real.exp (((232956569166666666666667068151/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (130) b023_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (130) b023_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((334474222860939759/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (130) b023_1_w := by decide +kernel
  have ed : ((374105524626308813/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (460803269166666666666667464191/1283321173333333333333335552000) (232956569166666666666667068151/962490880000000000000001664000) (130) b023_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s23_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_0 :=
  LocalHeight.absolute pe context job23 s23_0 b023_1 (460803269166666666666667464191/1283321173333333333333335552000) (100031602664659041/100000000000000000) ⟨(334474222860939759/1000000000000000000),(374105524626308813/500000000000000000),(19369584794368969/500000000000000000),(58799481262013441/20000000000000000),(653877278019199/250000000000000000)⟩ ⟨(460803269166666666666667464191/1283321173333333333333335552000),0,(105380447744634821/250000000000000000),(1000000),(6)⟩
    b023_1_check rfl (b023_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s23_1 := job23.block.steps[1]'(by decide +kernel)
theorem s23_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_1 :=
  S8FlexTree.price_substep r job23 _ s23_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ23K0End3D2.paid pe)
def s23_2 := job23.block.steps[2]'(by decide +kernel)
theorem s23_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_2 :=
  S8FlexTree.price_substep r job23 _ s23_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ23K0End3D2.paid pe)
def s23_3 := job23.block.steps[3]'(by decide +kernel)
theorem s23_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_3 :=
  S8FlexTree.price_substep r job23 _ s23_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ23K0End3D2.paid pe)
def s23_4 := job23.block.steps[4]'(by decide +kernel)
theorem s23_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_4 :=
  S8FlexTree.price_substep r job23 _ s23_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ23K4End5D2.paid pe)
def s23_5 := job23.block.steps[5]'(by decide +kernel)
theorem s23_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job23 s23_5 :=
  S8FlexTree.price_substep r job23 _ s23_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ23K4End5D2.paid pe)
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
end
end ClosedCusp.Dyadic250.Exec
