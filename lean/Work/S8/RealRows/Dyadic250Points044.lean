import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices010
import S8.RealRows.Dyadic250Prices011
import S8.RealRows.Dyadic250Prices012
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s44_0 := job44.block.steps[0]'(by decide +kernel)
theorem s44_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_0 :=
  S8FlexTree.price_substep r job44 _ s44_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ44K0End3D2.paid pe)
def s44_1 := job44.block.steps[1]'(by decide +kernel)
theorem s44_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_1 :=
  S8FlexTree.price_substep r job44 _ s44_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ44K0End3D2.paid pe)
def s44_2 := job44.block.steps[2]'(by decide +kernel)
theorem s44_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_2 :=
  S8FlexTree.price_substep r job44 _ s44_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ44K0End3D2.paid pe)
def s44_3 := job44.block.steps[3]'(by decide +kernel)
theorem s44_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_3 :=
  S8FlexTree.price_substep r job44 _ s44_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ44K0End3D2.paid pe)
def s44_4 := job44.block.steps[4]'(by decide +kernel)
theorem s44_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job44 s44_4 :=
  S8FlexTree.price_substep r job44 _ s44_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ44K4End4D2.paid pe)
theorem paid44 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job44.block.steps, PrimeHeightJob r job44 s := by
  intro s hs
  change s∈[s44_0,s44_1,s44_2,s44_3,s44_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s44_0_paid pe
  · exact s44_1_paid pe
  · exact s44_2_paid pe
  · exact s44_3_paid pe
  · exact s44_4_paid pe
#print axioms paid44
def s45_0 := job45.block.steps[0]'(by decide +kernel)
/-- plan block 45 (absolute), plan cells all; engine pair fee 0.0452603298, Lean charge ≤ 0.0452603298. -/
def b045_0 : PairBlock :=
  ⟨.square (82767951833333333333333476703/240622720000000000000000416000) (167596002663062563/500000000000000000) (984478427926823161/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(67997570273/250000000000), (13871833951/50000000000), (1000000000000000441/1000000000000000000), (21/50), (41211/200000), (83150637131700957/62500000000000000), (33120956099681/250000000000000000), 4, 430042552482, (16335707021057767/100000000000000000), 20, [((557/2000), (4730344997826311/200000000000000000)), ((291521/1000000), (69345709983880539/1000000000000000000)), ((304541/1000000), (113039390669889163/1000000000000000000))]⟩,
   (43631360833333333333333408421/160415146666666666666666944000), 700, (45260329818579007/1000000000000000000)⟩

theorem b045_0_check : b045_0.check r 254 = true := by decide +kernel

def b045_0_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2347996462433040816693/10000000000000000000000), (21/50), (250000000000000110112301834541/250000000000000000000000000000), (332998991378824504923901086843/250000000000000000000000000000), (336207058498358699637719/1000000000000000000000000000000)⟩
theorem b045_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((167596002663062563/500000000000000000):ℚ):ℝ)*ℓ + (((984478427926823161/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((82767951833333333333333476703/240622720000000000000000416000):ℚ)*ℓ)) (Real.exp (((43631360833333333333333408421/160415146666666666666666944000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (82767951833333333333333476703/240622720000000000000000416000) (43631360833333333333333408421/160415146666666666666666944000) (130) b045_0_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (82767951833333333333333476703/240622720000000000000000416000) (43631360833333333333333408421/160415146666666666666666944000) (130) b045_0_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((167596002663062563/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (82767951833333333333333476703/240622720000000000000000416000) (43631360833333333333333408421/160415146666666666666666944000) (130) b045_0_w := by decide +kernel
  have ed : ((984478427926823161/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (82767951833333333333333476703/240622720000000000000000416000) (43631360833333333333333408421/160415146666666666666666944000) (130) b045_0_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s45_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_0 :=
  LocalHeight.absolute pe context job45 s45_0 b045_0 (82767951833333333333333476703/240622720000000000000000416000) (100031602664659041/100000000000000000) ⟨(167596002663062563/500000000000000000),(984478427926823161/1000000000000000000),(3683522510564141/100000000000000000),(1459233434063984251/500000000000000000),(1225154787809747/500000000000000000)⟩ ⟨(82767951833333333333333476703/240622720000000000000000416000),0,(411032858618571709/1000000000000000000),(1000000),(6)⟩
    b045_0_check rfl (b045_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s45_1 := job45.block.steps[1]'(by decide +kernel)
theorem s45_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_1 :=
  S8FlexTree.price_substep r job45 _ s45_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K0End3D2.paid pe)
def s45_2 := job45.block.steps[2]'(by decide +kernel)
theorem s45_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_2 :=
  S8FlexTree.price_substep r job45 _ s45_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K0End3D2.paid pe)
def s45_3 := job45.block.steps[3]'(by decide +kernel)
theorem s45_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_3 :=
  S8FlexTree.price_substep r job45 _ s45_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K0End3D2.paid pe)
def s45_4 := job45.block.steps[4]'(by decide +kernel)
theorem s45_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_4 :=
  S8FlexTree.price_substep r job45 _ s45_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K4End7D2.paid pe)
def s45_5 := job45.block.steps[5]'(by decide +kernel)
theorem s45_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_5 :=
  S8FlexTree.price_substep r job45 _ s45_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K4End7D2.paid pe)
def s45_6 := job45.block.steps[6]'(by decide +kernel)
theorem s45_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_6 :=
  S8FlexTree.price_substep r job45 _ s45_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K4End7D2.paid pe)
def s45_7 := job45.block.steps[7]'(by decide +kernel)
theorem s45_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_7 :=
  S8FlexTree.price_substep r job45 _ s45_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K4End7D2.paid pe)
def s45_8 := job45.block.steps[8]'(by decide +kernel)
theorem s45_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_8 :=
  S8FlexTree.price_substep r job45 _ s45_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K8End11D2.paid pe)
def s45_9 := job45.block.steps[9]'(by decide +kernel)
theorem s45_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_9 :=
  S8FlexTree.price_substep r job45 _ s45_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K8End11D2.paid pe)
def s45_10 := job45.block.steps[10]'(by decide +kernel)
theorem s45_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_10 :=
  S8FlexTree.price_substep r job45 _ s45_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K8End11D2.paid pe)
def s45_11 := job45.block.steps[11]'(by decide +kernel)
theorem s45_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_11 :=
  S8FlexTree.price_substep r job45 _ s45_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K8End11D2.paid pe)
def s45_12 := job45.block.steps[12]'(by decide +kernel)
theorem s45_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_12 :=
  S8FlexTree.price_substep r job45 _ s45_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K12End15D2.paid pe)
def s45_13 := job45.block.steps[13]'(by decide +kernel)
theorem s45_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_13 :=
  S8FlexTree.price_substep r job45 _ s45_13 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K12End15D2.paid pe)
def s45_14 := job45.block.steps[14]'(by decide +kernel)
theorem s45_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_14 :=
  S8FlexTree.price_substep r job45 _ s45_14 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K12End15D2.paid pe)
def s45_15 := job45.block.steps[15]'(by decide +kernel)
theorem s45_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_15 :=
  S8FlexTree.price_substep r job45 _ s45_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K12End15D2.paid pe)
def s45_16 := job45.block.steps[16]'(by decide +kernel)
theorem s45_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_16 :=
  S8FlexTree.price_substep r job45 _ s45_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K16End17D2.paid pe)
def s45_17 := job45.block.steps[17]'(by decide +kernel)
theorem s45_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job45 s45_17 :=
  S8FlexTree.price_substep r job45 _ s45_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ45K16End17D2.paid pe)
theorem paid45 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job45.block.steps, PrimeHeightJob r job45 s := by
  intro s hs
  change s∈[s45_0,s45_1,s45_2,s45_3,s45_4,s45_5,s45_6,s45_7,s45_8,s45_9,s45_10,s45_11,s45_12,s45_13,s45_14,s45_15,s45_16,s45_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s45_0_paid pe
  · exact s45_1_paid pe
  · exact s45_2_paid pe
  · exact s45_3_paid pe
  · exact s45_4_paid pe
  · exact s45_5_paid pe
  · exact s45_6_paid pe
  · exact s45_7_paid pe
  · exact s45_8_paid pe
  · exact s45_9_paid pe
  · exact s45_10_paid pe
  · exact s45_11_paid pe
  · exact s45_12_paid pe
  · exact s45_13_paid pe
  · exact s45_14_paid pe
  · exact s45_15_paid pe
  · exact s45_16_paid pe
  · exact s45_17_paid pe
#print axioms paid45
def s46_0 := job46.block.steps[0]'(by decide +kernel)
/-- plan block 46 (absolute), plan cells all; engine pair fee 0.0378213946, Lean charge ≤ 0.0378213946. -/
def b046_1 : PairBlock :=
  ⟨.square (328450753166666666666667235687/962490880000000000000001664000) (1672084447794339/5000000000000000) (1025585392770993477/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(277436679019/1000000000000), (141441538473/500000000000), (1000000000000000217/1000000000000000000), (21/50), (200609/1000000), (332496760510042143/250000000000000000), (167746496652619/1000000000000000000), 4, 211855441644, (81678535222340603/500000000000000000), 20, [((56517/200000), (18386666852139571/1000000000000000000)), ((146441/500000), (10835414818135081/200000000000000000)), ((303179/1000000), (44365333361259863/500000000000000000))]⟩,
   (33378784166666666666666724097/120311360000000000000000208000), 700, (7564278916623629/200000000000000000)⟩

theorem b046_1_check : b046_1.check r 254 = true := by decide +kernel

def b046_1_w : Q5.RestrictedCheck.SlabWit := ⟨26, (25878109648241417669/125000000000000000000), (21/50), (1000000000000000216970934335529/1000000000000000000000000000000), (332998865048959600257007698471/250000000000000000000000000000), (378317013466580997433843/1000000000000000000000000000000)⟩
theorem b046_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((1672084447794339/5000000000000000):ℚ):ℝ)*ℓ + (((1025585392770993477/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((328450753166666666666667235687/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((33378784166666666666666724097/120311360000000000000000208000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (328450753166666666666667235687/962490880000000000000001664000) (33378784166666666666666724097/120311360000000000000000208000) (130) b046_1_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (328450753166666666666667235687/962490880000000000000001664000) (33378784166666666666666724097/120311360000000000000000208000) (130) b046_1_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((1672084447794339/5000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (328450753166666666666667235687/962490880000000000000001664000) (33378784166666666666666724097/120311360000000000000000208000) (130) b046_1_w := by decide +kernel
  have ed : ((1025585392770993477/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (328450753166666666666667235687/962490880000000000000001664000) (33378784166666666666666724097/120311360000000000000000208000) (130) b046_1_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s46_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_0 :=
  LocalHeight.absolute pe context job46 s46_0 b046_1 (328450753166666666666667235687/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(1672084447794339/5000000000000000),(1025585392770993477/1000000000000000000),(36551581826539389/1000000000000000000),(292242336683122429/100000000000000000),(2437965124718829/1000000000000000000)⟩ ⟨(328450753166666666666667235687/962490880000000000000001664000),0,(204723628296435487/500000000000000000),(1000000),(6)⟩
    b046_1_check rfl (b046_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s46_1 := job46.block.steps[1]'(by decide +kernel)
theorem s46_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_1 :=
  S8FlexTree.price_substep r job46 _ s46_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K0End3D2.paid pe)
def s46_2 := job46.block.steps[2]'(by decide +kernel)
theorem s46_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_2 :=
  S8FlexTree.price_substep r job46 _ s46_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K0End3D2.paid pe)
def s46_3 := job46.block.steps[3]'(by decide +kernel)
theorem s46_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_3 :=
  S8FlexTree.price_substep r job46 _ s46_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K0End3D2.paid pe)
def s46_4 := job46.block.steps[4]'(by decide +kernel)
theorem s46_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_4 :=
  S8FlexTree.price_substep r job46 _ s46_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K4End7D2.paid pe)
def s46_5 := job46.block.steps[5]'(by decide +kernel)
theorem s46_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_5 :=
  S8FlexTree.price_substep r job46 _ s46_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K4End7D2.paid pe)
def s46_6 := job46.block.steps[6]'(by decide +kernel)
theorem s46_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_6 :=
  S8FlexTree.price_substep r job46 _ s46_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K4End7D2.paid pe)
def s46_7 := job46.block.steps[7]'(by decide +kernel)
theorem s46_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_7 :=
  S8FlexTree.price_substep r job46 _ s46_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K4End7D2.paid pe)
def s46_8 := job46.block.steps[8]'(by decide +kernel)
theorem s46_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_8 :=
  S8FlexTree.price_substep r job46 _ s46_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K8End11D2.paid pe)
def s46_9 := job46.block.steps[9]'(by decide +kernel)
theorem s46_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_9 :=
  S8FlexTree.price_substep r job46 _ s46_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K8End11D2.paid pe)
def s46_10 := job46.block.steps[10]'(by decide +kernel)
theorem s46_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_10 :=
  S8FlexTree.price_substep r job46 _ s46_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K8End11D2.paid pe)
def s46_11 := job46.block.steps[11]'(by decide +kernel)
theorem s46_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_11 :=
  S8FlexTree.price_substep r job46 _ s46_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K8End11D2.paid pe)
def s46_12 := job46.block.steps[12]'(by decide +kernel)
theorem s46_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_12 :=
  S8FlexTree.price_substep r job46 _ s46_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K12End15D2.paid pe)
def s46_13 := job46.block.steps[13]'(by decide +kernel)
theorem s46_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_13 :=
  S8FlexTree.price_substep r job46 _ s46_13 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K12End15D2.paid pe)
def s46_14 := job46.block.steps[14]'(by decide +kernel)
theorem s46_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_14 :=
  S8FlexTree.price_substep r job46 _ s46_14 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K12End15D2.paid pe)
def s46_15 := job46.block.steps[15]'(by decide +kernel)
theorem s46_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_15 :=
  S8FlexTree.price_substep r job46 _ s46_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K12End15D2.paid pe)
def s46_16 := job46.block.steps[16]'(by decide +kernel)
theorem s46_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_16 :=
  S8FlexTree.price_substep r job46 _ s46_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K16End17D2.paid pe)
def s46_17 := job46.block.steps[17]'(by decide +kernel)
theorem s46_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job46 s46_17 :=
  S8FlexTree.price_substep r job46 _ s46_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ46K16End17D2.paid pe)
theorem paid46 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job46.block.steps, PrimeHeightJob r job46 s := by
  intro s hs
  change s∈[s46_0,s46_1,s46_2,s46_3,s46_4,s46_5,s46_6,s46_7,s46_8,s46_9,s46_10,s46_11,s46_12,s46_13,s46_14,s46_15,s46_16,s46_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s46_0_paid pe
  · exact s46_1_paid pe
  · exact s46_2_paid pe
  · exact s46_3_paid pe
  · exact s46_4_paid pe
  · exact s46_5_paid pe
  · exact s46_6_paid pe
  · exact s46_7_paid pe
  · exact s46_8_paid pe
  · exact s46_9_paid pe
  · exact s46_10_paid pe
  · exact s46_11_paid pe
  · exact s46_12_paid pe
  · exact s46_13_paid pe
  · exact s46_14_paid pe
  · exact s46_15_paid pe
  · exact s46_16_paid pe
  · exact s46_17_paid pe
#print axioms paid46
def s47_0 := job47.block.steps[0]'(by decide +kernel)
/-- plan block 47 (absolute), plan cells all; engine pair fee 0.0311856469, Lean charge ≤ 0.0311856469. -/
def b047_2 : PairBlock :=
  ⟨.square (18101649944444444444444475809/53471715555555555555555648000) (66676312234509613/200000000000000000) (533108004754774147/500000000000000000) (100031602664659041/100000000000000000),
   ⟨(56576615389/200000000000), (288329474873/1000000000000), (1000000000000000107/1000000000000000000), (21/50), (97581/500000), (13294511508877281/10000000000000000), (8496163707573/40000000000000000), 4, 104354542405, (2041963386500083/12500000000000000), 20, [((28667/100000), (13298071819278313/1000000000000000000)), ((73561/250000), (19687849254411333/500000000000000000)), ((150909/500000), (64790530102805029/1000000000000000000))]⟩,
   (136136190833333333333333567513/481245440000000000000000832000), 700, (3898205859137439/125000000000000000)⟩

theorem b047_2_check : b047_2.check r 254 = true := by decide +kernel

def b047_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (1795718807524224783469/10000000000000000000000), (21/50), (250000000000000026720666970283/250000000000000000000000000000), (8324968072406781659240758959/6250000000000000000000000000), (10642531072780253080347/25000000000000000000000000000)⟩
theorem b047_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((66676312234509613/200000000000000000):ℚ):ℝ)*ℓ + (((533108004754774147/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((18101649944444444444444475809/53471715555555555555555648000):ℚ)*ℓ)) (Real.exp (((136136190833333333333333567513/481245440000000000000000832000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (18101649944444444444444475809/53471715555555555555555648000) (136136190833333333333333567513/481245440000000000000000832000) (130) b047_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (18101649944444444444444475809/53471715555555555555555648000) (136136190833333333333333567513/481245440000000000000000832000) (130) b047_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((66676312234509613/200000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (18101649944444444444444475809/53471715555555555555555648000) (136136190833333333333333567513/481245440000000000000000832000) (130) b047_2_w := by decide +kernel
  have ed : ((533108004754774147/500000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (18101649944444444444444475809/53471715555555555555555648000) (136136190833333333333333567513/481245440000000000000000832000) (130) b047_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s47_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_0 :=
  LocalHeight.absolute pe context job47 s47_0 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(9065717076587033/250000000000000000),(2928651637413518161/1000000000000000000),(485790973218431/200000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(407867771191987913/1000000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_1 := job47.block.steps[1]'(by decide +kernel)
theorem s47_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_1 :=
  LocalHeight.absolute pe context job47 s47_1 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(38281278808807829/1000000000000000000),(2928651637413518161/1000000000000000000),(641037945877317/250000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(83813027309443933/200000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_2 := job47.block.steps[2]'(by decide +kernel)
theorem s47_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_2 :=
  LocalHeight.absolute pe context job47 s47_2 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(9866219509629/244140625000000),(2928651637413518161/1000000000000000000),(338359229140999/125000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(26910619242497657/62500000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_3 := job47.block.steps[3]'(by decide +kernel)
theorem s47_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_3 :=
  S8FlexTree.price_substep r job47 _ s47_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K0End3D2.paid pe)
def s47_4 := job47.block.steps[4]'(by decide +kernel)
theorem s47_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_4 :=
  S8FlexTree.price_substep r job47 _ s47_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K4End7D2.paid pe)
def s47_5 := job47.block.steps[5]'(by decide +kernel)
theorem s47_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_5 :=
  LocalHeight.absolute pe context job47 s47_5 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(1059649260774471/20000000000000000),(2928651637413518161/1000000000000000000),(887216162330757/250000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(246504237605723717/500000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_6 := job47.block.steps[6]'(by decide +kernel)
theorem s47_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_6 :=
  LocalHeight.absolute pe context job47 s47_6 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(13988692566913333/250000000000000000),(2928651637413518161/1000000000000000000),(2928090122521/781250000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(50664862902249473/100000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_7 := job47.block.steps[7]'(by decide +kernel)
theorem s47_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_7 :=
  S8FlexTree.price_substep r job47 _ s47_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K4End7D2.paid pe)
def s47_8 := job47.block.steps[8]'(by decide +kernel)
theorem s47_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_8 :=
  S8FlexTree.price_substep r job47 _ s47_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K8End11D2.paid pe)
def s47_9 := job47.block.steps[9]'(by decide +kernel)
theorem s47_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_9 :=
  LocalHeight.absolute pe context job47 s47_9 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(230245156815557/3125000000000000),(2928651637413518161/1000000000000000000),(4935120646865287/1000000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(581377947412489001/1000000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_10 := job47.block.steps[10]'(by decide +kernel)
theorem s47_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_10 :=
  LocalHeight.absolute pe context job47 s47_10 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(38923434947481959/500000000000000000),(2928651637413518161/1000000000000000000),(325895575613351/62500000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(298798831726073457/500000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_11 := job47.block.steps[11]'(by decide +kernel)
theorem s47_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_11 :=
  S8FlexTree.price_substep r job47 _ s47_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K8End11D2.paid pe)
def s47_12 := job47.block.steps[12]'(by decide +kernel)
theorem s47_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_12 :=
  S8FlexTree.price_substep r job47 _ s47_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K12End15D2.paid pe)
def s47_13 := job47.block.steps[13]'(by decide +kernel)
theorem s47_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_13 :=
  LocalHeight.absolute pe context job47 s47_13 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(20500974976272523/200000000000000000),(2928651637413518161/1000000000000000000),(1373193717264043/200000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(137148344258475431/200000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_14 := job47.block.steps[14]'(by decide +kernel)
theorem s47_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_14 :=
  LocalHeight.absolute pe context job47 s47_14 b047_2 (18101649944444444444444475809/53471715555555555555555648000) (100031602664659041/100000000000000000) ⟨(66676312234509613/200000000000000000),(533108004754774147/500000000000000000),(108304173593340953/1000000000000000000),(2928651637413518161/1000000000000000000),(7254416480385887/1000000000000000000)⟩ ⟨(18101649944444444444444475809/53471715555555555555555648000),0,(88109131976850153/125000000000000000),(1000000),(5)⟩
    b047_2_check rfl (b047_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s47_15 := job47.block.steps[15]'(by decide +kernel)
theorem s47_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_15 :=
  S8FlexTree.price_substep r job47 _ s47_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K12End15D2.paid pe)
def s47_16 := job47.block.steps[16]'(by decide +kernel)
theorem s47_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_16 :=
  S8FlexTree.price_substep r job47 _ s47_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K16End18D2.paid pe)
def s47_17 := job47.block.steps[17]'(by decide +kernel)
theorem s47_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_17 :=
  S8FlexTree.price_substep r job47 _ s47_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K16End18D2.paid pe)
def s47_18 := job47.block.steps[18]'(by decide +kernel)
theorem s47_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job47 s47_18 :=
  S8FlexTree.price_substep r job47 _ s47_18 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ47K16End18D2.paid pe)
theorem paid47 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job47.block.steps, PrimeHeightJob r job47 s := by
  intro s hs
  change s∈[s47_0,s47_1,s47_2,s47_3,s47_4,s47_5,s47_6,s47_7,s47_8,s47_9,s47_10,s47_11,s47_12,s47_13,s47_14,s47_15,s47_16,s47_17,s47_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s47_0_paid pe
  · exact s47_1_paid pe
  · exact s47_2_paid pe
  · exact s47_3_paid pe
  · exact s47_4_paid pe
  · exact s47_5_paid pe
  · exact s47_6_paid pe
  · exact s47_7_paid pe
  · exact s47_8_paid pe
  · exact s47_9_paid pe
  · exact s47_10_paid pe
  · exact s47_11_paid pe
  · exact s47_12_paid pe
  · exact s47_13_paid pe
  · exact s47_14_paid pe
  · exact s47_15_paid pe
  · exact s47_16_paid pe
  · exact s47_17_paid pe
  · exact s47_18_paid pe
#print axioms paid47
end
end ClosedCusp.Dyadic250.Exec
