import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S9High.Substep
import S8.RealRows.Dyadic250Prices009
import S8.RealRows.Dyadic250Prices010
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s40_0 := job40.block.steps[0]'(by decide +kernel)
theorem s40_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job40 s40_0 :=
  S8FlexTree.price_substep r job40 _ s40_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ40K0End3D2.paid pe)
def s40_1 := job40.block.steps[1]'(by decide +kernel)
theorem s40_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job40 s40_1 :=
  S8FlexTree.price_substep r job40 _ s40_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ40K0End3D2.paid pe)
def s40_2 := job40.block.steps[2]'(by decide +kernel)
theorem s40_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job40 s40_2 :=
  S8FlexTree.price_substep r job40 _ s40_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ40K0End3D2.paid pe)
def s40_3 := job40.block.steps[3]'(by decide +kernel)
theorem s40_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job40 s40_3 :=
  S8FlexTree.price_substep r job40 _ s40_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ40K0End3D2.paid pe)
def s40_4 := job40.block.steps[4]'(by decide +kernel)
theorem s40_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job40 s40_4 :=
  S8FlexTree.price_substep r job40 _ s40_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ40K4End4D2.paid pe)
theorem paid40 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job40.block.steps, PrimeHeightJob r job40 s := by
  intro s hs
  change s∈[s40_0,s40_1,s40_2,s40_3,s40_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s40_0_paid pe
  · exact s40_1_paid pe
  · exact s40_2_paid pe
  · exact s40_3_paid pe
  · exact s40_4_paid pe
#print axioms paid40
def s41_0 := job41.block.steps[0]'(by decide +kernel)
theorem s41_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job41 s41_0 :=
  S8FlexTree.price_substep r job41 _ s41_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ41K0End3D2.paid pe)
def s41_1 := job41.block.steps[1]'(by decide +kernel)
theorem s41_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job41 s41_1 :=
  S8FlexTree.price_substep r job41 _ s41_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ41K0End3D2.paid pe)
def s41_2 := job41.block.steps[2]'(by decide +kernel)
theorem s41_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job41 s41_2 :=
  S8FlexTree.price_substep r job41 _ s41_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ41K0End3D2.paid pe)
def s41_3 := job41.block.steps[3]'(by decide +kernel)
theorem s41_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job41 s41_3 :=
  S8FlexTree.price_substep r job41 _ s41_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ41K0End3D2.paid pe)
def s41_4 := job41.block.steps[4]'(by decide +kernel)
theorem s41_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job41 s41_4 :=
  S8FlexTree.price_substep r job41 _ s41_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ41K4End4D2.paid pe)
theorem paid41 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job41.block.steps, PrimeHeightJob r job41 s := by
  intro s hs
  change s∈[s41_0,s41_1,s41_2,s41_3,s41_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s41_0_paid pe
  · exact s41_1_paid pe
  · exact s41_2_paid pe
  · exact s41_3_paid pe
  · exact s41_4_paid pe
#print axioms paid41
def s42_0 := job42.block.steps[0]'(by decide +kernel)
/-- plan block 42 (absolute), plan cells all; engine pair fee 0.0539845214, Lean charge ≤ 0.0539845214. -/
def b042_2 : PairBlock :=
  ⟨.square (670006777166666666666667826999/1924981760000000000000003328000) (337111363771437879/1000000000000000000) (236152751855725233/250000000000000000) (100031602664659041/100000000000000000),
   ⟨(267905482647/1000000000000), (269267082129/1000000000000), (4000000000000003/4000000000000000), (21/50), (106091/500000), (332695226306309223/250000000000000000), (101591231230259/1000000000000000000), 4, 953742923635, (2552454220090027/15625000000000000), 20, [((275777/1000000), (14479163251322021/500000000000000000)), ((291521/1000000), (84477802746580303/1000000000000000000)), ((4801/15625), (34268267823241973/250000000000000000))]⟩,
   (171904389166666666666666962559/641660586666666666666667776000), 700, (26992260688384803/500000000000000000)⟩

theorem b042_2_check : b042_2.check r 254 = true := by decide +kernel

def b042_2_w : Q5.RestrictedCheck.SlabWit := ⟨26, (2617370935212689735963/10000000000000000000000), (21/50), (100000000000000074905988211993/100000000000000000000000000000), (332999155004271984064425245373/250000000000000000000000000000), (281665242671978524918209/1000000000000000000000000000000)⟩
theorem b042_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((337111363771437879/1000000000000000000):ℚ):ℝ)*ℓ + (((236152751855725233/250000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((670006777166666666666667826999/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((171904389166666666666666962559/641660586666666666666667776000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (670006777166666666666667826999/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_2_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (670006777166666666666667826999/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_2_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((337111363771437879/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (670006777166666666666667826999/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_2_w := by decide +kernel
  have ed : ((236152751855725233/250000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (670006777166666666666667826999/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_2_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s42_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_0 :=
  LocalHeight.absolute pe context job42 s42_0 b042_2 (670006777166666666666667826999/1924981760000000000000003328000) (100031602664659041/100000000000000000) ⟨(337111363771437879/1000000000000000000),(236152751855725233/250000000000000000),(21076544954297473/200000000000000000),(2904754494379280383/1000000000000000000),(3472321964829507/500000000000000000)⟩ ⟨(670006777166666666666667826999/1924981760000000000000003328000),0,(173807934187861649/250000000000000000),(1000000),(6)⟩
    b042_2_check rfl (b042_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s42_1 := job42.block.steps[1]'(by decide +kernel)
theorem s42_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_1 :=
  S8FlexTree.price_substep r job42 _ s42_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ42K0End3D2.paid pe)
def s42_2 := job42.block.steps[2]'(by decide +kernel)
theorem s42_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_2 :=
  S8FlexTree.price_substep r job42 _ s42_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ42K0End3D2.paid pe)
def s42_3 := job42.block.steps[3]'(by decide +kernel)
theorem s42_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_3 :=
  S8FlexTree.price_substep r job42 _ s42_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ42K0End3D2.paid pe)
def s42_4 := job42.block.steps[4]'(by decide +kernel)
theorem s42_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_4 :=
  S8FlexTree.price_substep r job42 _ s42_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ42K4End5D2.paid pe)
def s42_5 := job42.block.steps[5]'(by decide +kernel)
/-- plan block 42 (absolute), plan cells all; engine pair fee 0.0500286419, Lean charge ≤ 0.0500286419. -/
def b042_3 : PairBlock :=
  ⟨.square (666304889166666666666667820599/1924981760000000000000003328000) (335686324076138571/1000000000000000000) (952810609555472157/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(267905482647/1000000000000), (269267082129/1000000000000), (4000000000000003/4000000000000000), (21/50), (106091/500000), (332695226306309223/250000000000000000), (101591231230259/1000000000000000000), 4, 953742923635, (2552454220090027/15625000000000000), 20, [((275777/1000000), (14479163251322021/500000000000000000)), ((291521/1000000), (84477802746580303/1000000000000000000)), ((4801/15625), (34268267823241973/250000000000000000))]⟩,
   (171904389166666666666666962559/641660586666666666666667776000), 700, (25014320942498997/500000000000000000)⟩

theorem b042_3_check : b042_3.check r 254 = true := by decide +kernel

def b042_3_w : Q5.RestrictedCheck.SlabWit := ⟨26, (160122889588135342349/625000000000000000000), (21/50), (100000000000000074905988211993/100000000000000000000000000000), (332999081570721391340511105681/250000000000000000000000000000), (306143092869553162964773/1000000000000000000000000000000)⟩
theorem b042_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335686324076138571/1000000000000000000):ℚ):ℝ)*ℓ + (((952810609555472157/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((666304889166666666666667820599/1924981760000000000000003328000):ℚ)*ℓ)) (Real.exp (((171904389166666666666666962559/641660586666666666666667776000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (666304889166666666666667820599/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_3_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (666304889166666666666667820599/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_3_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335686324076138571/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (666304889166666666666667820599/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_3_w := by decide +kernel
  have ed : ((952810609555472157/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (666304889166666666666667820599/1924981760000000000000003328000) (171904389166666666666666962559/641660586666666666666667776000) (130) b042_3_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s42_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job42 s42_5 :=
  LocalHeight.absolute pe context job42 s42_5 b042_3 (666304889166666666666667820599/1924981760000000000000003328000) (100031602664659041/100000000000000000) ⟨(335686324076138571/1000000000000000000),(952810609555472157/1000000000000000000),(27253372884676443/500000000000000000),(1458150153520568907/500000000000000000),(905133799197591/250000000000000000)⟩ ⟨(666304889166666666666667820599/1924981760000000000000003328000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b042_3_check rfl (b042_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid42 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job42.block.steps, PrimeHeightJob r job42 s := by
  intro s hs
  change s∈[s42_0,s42_1,s42_2,s42_3,s42_4,s42_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s42_0_paid pe
  · exact s42_1_paid pe
  · exact s42_2_paid pe
  · exact s42_3_paid pe
  · exact s42_4_paid pe
  · exact s42_5_paid pe
#print axioms paid42
def s43_0 := job43.block.steps[0]'(by decide +kernel)
/-- plan block 43 (absolute), plan cells all; engine pair fee 0.0518424465, Lean charge ≤ 0.0518424465. -/
def b043_4 : PairBlock :=
  ⟨.square (1337392500166666666666668982873/3849963520000000000000006656000) (337007558953599239/1000000000000000000) (955011712899112597/1000000000000000000) (100031602664659041/100000000000000000),
   ⟨(16829192633/62500000000), (270628681611/1000000000000), (250000000000000157/250000000000000000), (21/50), (210821/1000000), (166338355577599143/125000000000000000), (53881474133619/500000000000000000), 4, 799082474868, (163357070105599197/1000000000000000000), 20, [((138399/500000), (27584240887502989/1000000000000000000)), ((291861/1000000), (40286952068814511/500000000000000000)), ((76731/250000), (32724100635066249/250000000000000000))]⟩,
   (259167110833333333333333779401/962490880000000000000001664000), 700, (51842446534911511/1000000000000000000)⟩

theorem b043_4_check : b043_4.check r 254 = true := by decide +kernel

def b043_4_w : Q5.RestrictedCheck.SlabWit := ⟨26, (636774178756972336831/2500000000000000000000), (21/50), (250000000000000156885562141003/250000000000000000000000000000), (83249782426106572837555048149/62500000000000000000000000000), (72524631142387481650617/250000000000000000000000000000)⟩
theorem b043_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((337007558953599239/1000000000000000000):ℚ):ℝ)*ℓ + (((955011712899112597/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1337392500166666666666668982873/3849963520000000000000006656000):ℚ)*ℓ)) (Real.exp (((259167110833333333333333779401/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (1337392500166666666666668982873/3849963520000000000000006656000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_4_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (1337392500166666666666668982873/3849963520000000000000006656000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_4_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((337007558953599239/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (1337392500166666666666668982873/3849963520000000000000006656000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_4_w := by decide +kernel
  have ed : ((955011712899112597/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (1337392500166666666666668982873/3849963520000000000000006656000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_4_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s43_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_0 :=
  LocalHeight.absolute pe context job43 s43_0 b043_4 (1337392500166666666666668982873/3849963520000000000000006656000) (100031602664659041/100000000000000000) ⟨(337007558953599239/1000000000000000000),(955011712899112597/1000000000000000000),(108110292764677553/1000000000000000000),(1452482975124397831/500000000000000000),(1781343365904259/250000000000000000)⟩ ⟨(1337392500166666666666668982873/3849963520000000000000006656000),0,(176042856840052411/250000000000000000),(1000000),(6)⟩
    b043_4_check rfl (b043_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s43_1 := job43.block.steps[1]'(by decide +kernel)
theorem s43_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_1 :=
  S8FlexTree.price_substep r job43 _ s43_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ43K0End3D2.paid pe)
def s43_2 := job43.block.steps[2]'(by decide +kernel)
theorem s43_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_2 :=
  S8FlexTree.price_substep r job43 _ s43_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ43K0End3D2.paid pe)
def s43_3 := job43.block.steps[3]'(by decide +kernel)
theorem s43_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_3 :=
  S8FlexTree.price_substep r job43 _ s43_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ43K0End3D2.paid pe)
def s43_4 := job43.block.steps[4]'(by decide +kernel)
theorem s43_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_4 :=
  S8FlexTree.price_substep r job43 _ s43_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ43K4End5D2.paid pe)
def s43_5 := job43.block.steps[5]'(by decide +kernel)
/-- plan block 43 (absolute), plan cells all; engine pair fee 0.0479368757, Lean charge ≤ 0.0479368757. -/
def b043_5 : PairBlock :=
  ⟨.square (102306824935897435897436074621/296151040000000000000000512000) (335568994246344577/1000000000000000000) (120403427660071087/125000000000000000) (100031602664659041/100000000000000000),
   ⟨(16829192633/62500000000), (270628681611/1000000000000), (250000000000000157/250000000000000000), (21/50), (210821/1000000), (166338355577599143/125000000000000000), (53881474133619/500000000000000000), 4, 799082474868, (163357070105599197/1000000000000000000), 20, [((138399/500000), (27584240887502989/1000000000000000000)), ((291861/1000000), (40286952068814511/500000000000000000)), ((76731/250000), (32724100635066249/250000000000000000))]⟩,
   (259167110833333333333333779401/962490880000000000000001664000), 700, (9587375130901573/200000000000000000)⟩

theorem b043_5_check : b043_5.check r 254 = true := by decide +kernel

def b043_5_w : Q5.RestrictedCheck.SlabWit := ⟨26, (124579156389808441441/500000000000000000000), (21/50), (250000000000000156885562141003/250000000000000000000000000000), (41624881759027081958402940837/31250000000000000000000000000), (39413657639347199019721/125000000000000000000000000000)⟩
theorem b043_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((335568994246344577/1000000000000000000):ℚ):ℝ)*ℓ + (((120403427660071087/125000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((102306824935897435897436074621/296151040000000000000000512000):ℚ)*ℓ)) (Real.exp (((259167110833333333333333779401/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.SlabOK (102306824935897435897436074621/296151040000000000000000512000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_5_w := by decide +kernel
  have h := Q5.RestrictedCheck.slab_lower pe (102306824935897435897436074621/296151040000000000000000512000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_5_w hok ℓ (by rw [← e1]; exact hl)
  have eg : ((335568994246344577/1000000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabG (102306824935897435897436074621/296151040000000000000000512000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_5_w := by decide +kernel
  have ed : ((120403427660071087/125000000000000000):ℚ) ≤ Q5.RestrictedCheck.slabD (102306824935897435897436074621/296151040000000000000000512000) (259167110833333333333333779401/962490880000000000000001664000) (130) b043_5_w := by decide +kernel
  exact gram_round_le h eg ed (le_trans (by rw [e1]; norm_num) hl)

theorem s43_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job43 s43_5 :=
  LocalHeight.absolute pe context job43 s43_5 b043_5 (102306824935897435897436074621/296151040000000000000000512000) (100031602664659041/100000000000000000) ⟨(335568994246344577/1000000000000000000),(120403427660071087/125000000000000000),(27253372884676443/500000000000000000),(2916627458941430919/1000000000000000000),(724264125683817/200000000000000000)⟩ ⟨(102306824935897435897436074621/296151040000000000000000512000),0,(500000000000000009/1000000000000000000),(1000000),(6)⟩
    b043_5_check rfl (b043_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid43 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job43.block.steps, PrimeHeightJob r job43 s := by
  intro s hs
  change s∈[s43_0,s43_1,s43_2,s43_3,s43_4,s43_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s43_0_paid pe
  · exact s43_1_paid pe
  · exact s43_2_paid pe
  · exact s43_3_paid pe
  · exact s43_4_paid pe
  · exact s43_5_paid pe
#print axioms paid43
end
end ClosedCusp.Dyadic250.Exec
