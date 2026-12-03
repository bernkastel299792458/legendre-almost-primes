import S8.RealRows.Dyadic250Plan
import S8.RealRows.Bank293Row250Block0
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row250Block1
import S8.RealRows.Bank293Row250Block2
import CapsGroup113
import CapsGroup109
import CapsGroup127
import S8.RealRows.CommonWheel250All
import Caps67u1
import S8.RealRows.Bank293Row250Block3
import S8.RealRows.Dyadic250Prices014
import S8.RealRows.Dyadic250Prices015
import S8.RealRows.Dyadic250Prices016
import S8.RealRows.ActualCoupon250J105K12End15PureD2
import S8.RealRows.ActualCoupon250J105K16End19PureD2
import S8.RealRows.ActualCoupon250J105K20End23PureD2
import S8.RealRows.ActualCoupon250J105K24End27PureD2
import S8.RealRows.ActualCoupon250J105K28End31PureD2
import S8.RealRows.ActualCoupon250J105K32End35PureD2
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s99_0 := job99.block.steps[0]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_0 : PairBlock :=
  ⟨.square (108282203166666666666666861187/962490880000000000000001664000) (56251028148270177/500000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(364743853469/500000000000), (92547562849/125000000000), (1000000000000000001/1000000000000000000), (21/50), (54327/1000000), (24041548739759691/125000000000000000), (47486150420080103/500000000000000000), 1, 1167, (253995641904018077/1000000000000000000), 20, [((364743853469/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (108282203166666666666666861187/962490880000000000000001664000), 700, (0)⟩

theorem b099_0_check : b099_0.check r 254 = true := by decide +kernel

theorem b099_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((56251028148270177/500000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((108282203166666666666666861187/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((108282203166666666666666861187/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (108282203166666666666666861187/962490880000000000000001664000) (130) (1659/1250) (3817206957532096025156507473/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (108282203166666666666666861187/962490880000000000000001664000) (130) (1659/1250) (3817206957532096025156507473/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 :=
  LocalHeight.absolute pe context job99 s99_0 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(8937539168133923/1000000000000000000),(1019987580520016171/125000000000000000),(4638732096811193/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(50636958141509713/250000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_1 := job99.block.steps[1]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_1 : PairBlock :=
  ⟨.square (4963/41600) (23860576923076923/200000000000000000) (3319/2500) (100031602664659041/100000000000000000),
   ⟨(364743853469/500000000000), (1169/1600), (1000000000000000001/1000000000000000000), (21/50), (11161/200000), (32879496261497781/125000000000000000), (44540167912834073/500000000000000000), 1, 1414, (118565205199848487/500000000000000000), 20, [((364743853469/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (4963/41600), 700, (0)⟩

theorem b099_1_check : b099_1.check r 254 = true := by decide +kernel

theorem b099_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23860576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((3319/2500):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4963/41600):ℚ)*ℓ)) (Real.exp (((4963/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4963/41600) (130) (3319/2500) (227430129110474898257145953/40000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4963/41600) (130) (3319/2500) (227430129110474898257145953/40000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 :=
  LocalHeight.absolute pe context job99 s99_1 b099_1 (4963/41600) (100031602664659041/100000000000000000) ⟨(23860576923076923/200000000000000000),(3319/2500),(70455861600185723/200000000000000000),(7730701414241920993/1000000000000000000),(164133057895207191/1000000000000000000)⟩ ⟨(4963/41600),0,(254326833513937327/200000000000000000),(1000000),(2)⟩
    b099_1_check rfl (b099_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_2 := job99.block.steps[2]'(by decide +kernel)
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 :=
  LocalHeight.absolute pe context job99 s99_2 b099_1 (4963/41600) (100031602664659041/100000000000000000) ⟨(23860576923076923/200000000000000000),(3319/2500),(196633941591416329/500000000000000000),(7730701414241920993/1000000000000000000),(458075870287869/2500000000000000)⟩ ⟨(4963/41600),0,(1343577930231021027/1000000000000000000),(1000000),(2)⟩
    b099_1_check rfl (b099_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_3 := job99.block.steps[3]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_2 : PairBlock :=
  ⟨.square (4883/41600) (29344951923076923/250000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(364743853469/500000000000), (1169/1600), (1000000000000000001/1000000000000000000), (21/50), (28383/500000), (15331852381345047/50000000000000000), (17089382539551651/200000000000000000), 1, 1602, (227964979717060877/1000000000000000000), 20, [((364743853469/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (4883/41600), 700, (0)⟩

theorem b099_2_check : b099_2.check r 254 = true := by decide +kernel

theorem b099_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((29344951923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4883/41600):ℚ)*ℓ)) (Real.exp (((4883/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4883/41600) (130) (1659/1250) (3089934103916388592773991691/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4883/41600) (130) (1659/1250) (3089934103916388592773991691/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 :=
  LocalHeight.absolute pe context job99 s99_3 b099_2 (4883/41600) (100031602664659041/100000000000000000) ⟨(29344951923076923/250000000000000000),(1659/1250),(150433984925682577/1000000000000000000),(156951052316522313/20000000000000000),(36111006288269667/500000000000000000)⟩ ⟨(4883/41600),0,(103872746307444121/125000000000000000),(1000000),(2)⟩
    b099_2_check rfl (b099_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_4 := job99.block.steps[4]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_3 : PairBlock :=
  ⟨.square (4937/41600) (23735576923076923/200000000000000000) (3319/2500) (100031602664659041/100000000000000000),
   ⟨(1169/1600), (1171/1600), (1000000000000000001/1000000000000000000), (21/50), (13873/250000), (3881851298842029/15625000000000000), (5643549567052657/62500000000000000), 1, 1358, (24038250712932973/100000000000000000), 20, [((1169/3200), (-346573590279972143/500000000000000000))]⟩,
   (4937/41600), 700, (0)⟩

theorem b099_3_check : b099_3.check r 254 = true := by decide +kernel

theorem b099_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23735576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((3319/2500):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4937/41600):ℚ)*ℓ)) (Real.exp (((4937/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4937/41600) (130) (3319/2500) (730230825115947962147405241/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4937/41600) (130) (3319/2500) (730230825115947962147405241/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 :=
  LocalHeight.absolute pe context job99 s99_4 b099_3 (4937/41600) (100031602664659041/100000000000000000) ⟨(23735576923076923/200000000000000000),(3319/2500),(78890697761300497/250000000000000000),(19420587763912231/2500000000000000),(148455537212507439/1000000000000000000)⟩ ⟨(4937/41600),0,(1203542734475108703/1000000000000000000),(1000000),(2)⟩
    b099_3_check rfl (b099_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_5 := job99.block.steps[5]'(by decide +kernel)
theorem s99_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_5 :=
  LocalHeight.absolute pe context job99 s99_5 b099_3 (4937/41600) (100031602664659041/100000000000000000) ⟨(23735576923076923/200000000000000000),(3319/2500),(70455861600185723/200000000000000000),(19420587763912231/2500000000000000),(165728708840824521/1000000000000000000)⟩ ⟨(4937/41600),0,(254326833513937327/200000000000000000),(1000000),(2)⟩
    b099_3_check rfl (b099_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_6 := job99.block.steps[6]'(by decide +kernel)
theorem s99_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_6 :=
  LocalHeight.absolute pe context job99 s99_6 b099_3 (4937/41600) (100031602664659041/100000000000000000) ⟨(23735576923076923/200000000000000000),(3319/2500),(196633941591416329/500000000000000000),(19420587763912231/2500000000000000),(92505828511908027/500000000000000000)⟩ ⟨(4937/41600),0,(1343577930231021027/1000000000000000000),(1000000),(2)⟩
    b099_3_check rfl (b099_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_7 := job99.block.steps[7]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_4 : PairBlock :=
  ⟨.square (4857/41600) (29188701923076923/250000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(1169/1600), (1171/1600), (1000000000000000001/1000000000000000000), (21/50), (28227/500000), (14634000174648177/50000000000000000), (17321999941783941/200000000000000000), 1, 1539, (230772811434200313/1000000000000000000), 20, [((1169/3200), (-346573590279972143/500000000000000000))]⟩,
   (4857/41600), 700, (0)⟩

theorem b099_4_check : b099_4.check r 254 = true := by decide +kernel

theorem b099_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((29188701923076923/250000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4857/41600):ℚ)*ℓ)) (Real.exp (((4857/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4857/41600) (130) (1659/1250) (793690840903752132104693793/125000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4857/41600) (130) (1659/1250) (793690840903752132104693793/125000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_7 :=
  LocalHeight.absolute pe context job99 s99_7 b099_4 (4857/41600) (100031602664659041/100000000000000000) ⟨(29188701923076923/250000000000000000),(1659/1250),(150433984925682577/1000000000000000000),(78862323805429547/10000000000000000),(72934810619929581/1000000000000000000)⟩ ⟨(4857/41600),0,(103872746307444121/125000000000000000),(1000000),(2)⟩
    b099_4_check rfl (b099_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_8 := job99.block.steps[8]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_5 : PairBlock :=
  ⟨.square (4911/41600) (23610576923076923/200000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(1171/1600), (1173/1600), (1000000000000000001/1000000000000000000), (21/50), (2759/50000), (14605578204871317/62500000000000000), (22881473931709561/250000000000000000), 1, 1304, (121900241817188909/500000000000000000), 20, [((1171/3200), (-346573590279972143/500000000000000000))]⟩,
   (4911/41600), 700, (0)⟩

theorem b099_5_check : b099_5.check r 254 = true := by decide +kernel

theorem b099_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23610576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4911/41600):ℚ)*ℓ)) (Real.exp (((4911/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4911/41600) (130) (1659/1250) (3001112635537552958502783933/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4911/41600) (130) (1659/1250) (3001112635537552958502783933/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_8 :=
  LocalHeight.absolute pe context job99 s99_8 b099_5 (4911/41600) (100031602664659041/100000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(78890697761300497/250000000000000000),(3903159792253078907/500000000000000000),(18739127261945307/125000000000000000)⟩ ⟨(4911/41600),0,(1203542734475108703/1000000000000000000),(1000000),(2)⟩
    b099_5_check rfl (b099_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_9 := job99.block.steps[9]'(by decide +kernel)
theorem s99_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_9 :=
  LocalHeight.absolute pe context job99 s99_9 b099_5 (4911/41600) (100031602664659041/100000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(70455861600185723/200000000000000000),(3903159792253078907/500000000000000000),(6694230850236157/40000000000000000)⟩ ⟨(4911/41600),0,(254326833513937327/200000000000000000),(1000000),(2)⟩
    b099_5_check rfl (b099_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_10 := job99.block.steps[10]'(by decide +kernel)
theorem s99_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_10 :=
  LocalHeight.absolute pe context job99 s99_10 b099_5 (4911/41600) (100031602664659041/100000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(196633941591416329/500000000000000000),(3903159792253078907/500000000000000000),(93414016102339733/500000000000000000)⟩ ⟨(4911/41600),0,(1343577930231021027/1000000000000000000),(1000000),(2)⟩
    b099_5_check rfl (b099_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_11 := job99.block.steps[11]'(by decide +kernel)
theorem s99_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_11 :=
  LocalHeight.absolute pe context job99 s99_11 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(22445578001172981/1000000000000000000),(1019987580520016171/125000000000000000),(5824814926503949/500000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(256787574363063/800000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_12 := job99.block.steps[12]'(by decide +kernel)
theorem s99_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_12 :=
  LocalHeight.absolute pe context job99 s99_12 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(11847455394714709/500000000000000000),(1019987580520016171/125000000000000000),(3074513608899607/250000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(13191863578678389/40000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_13 := job99.block.steps[13]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_6 : PairBlock :=
  ⟨.square (977/8320) (23485576923076923/200000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(1173/1600), (47/64), (1000000000000000001/1000000000000000000), (21/50), (54867/1000000), (13668188335414659/62500000000000000), (23193937221528447/250000000000000000), 1, 1252, (247389630293284453/1000000000000000000), 20, [((1173/3200), (-346573590279972143/500000000000000000))]⟩,
   (977/8320), 700, (0)⟩

theorem b099_6_check : b099_6.check r 254 = true := by decide +kernel

theorem b099_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23485576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((977/8320):ℚ)*ℓ)) (Real.exp (((977/8320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (977/8320) (130) (1659/1250) (1233401376852730561705240583/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (977/8320) (130) (1659/1250) (1233401376852730561705240583/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_13 :=
  LocalHeight.absolute pe context job99 s99_13 b099_6 (977/8320) (100031602664659041/100000000000000000) ⟨(23485576923076923/200000000000000000),(1659/1250),(70455861600185723/200000000000000000),(7844592959287762299/1000000000000000000),(168998764320835777/1000000000000000000)⟩ ⟨(977/8320),0,(254326833513937327/200000000000000000),(1000000),(2)⟩
    b099_6_check rfl (b099_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_14 := job99.block.steps[14]'(by decide +kernel)
theorem s99_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_14 :=
  LocalHeight.absolute pe context job99 s99_14 b099_6 (977/8320) (100031602664659041/100000000000000000) ⟨(23485576923076923/200000000000000000),(1659/1250),(196633941591416329/500000000000000000),(7844592959287762299/1000000000000000000),(188662191606196517/1000000000000000000)⟩ ⟨(977/8320),0,(1343577930231021027/1000000000000000000),(1000000),(2)⟩
    b099_6_check rfl (b099_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_15 := job99.block.steps[15]'(by decide +kernel)
theorem s99_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_15 :=
  LocalHeight.absolute pe context job99 s99_15 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(121349093048339/3906250000000000),(1019987580520016171/125000000000000000),(16123444730895167/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(75524327514485881/200000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_16 := job99.block.steps[16]'(by decide +kernel)
theorem s99_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_16 :=
  LocalHeight.absolute pe context job99 s99_16 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(16397241343175137/500000000000000000),(1019987580520016171/125000000000000000),(8510442112403869/500000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(38798864310851787/100000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_17 := job99.block.steps[17]'(by decide +kernel)
/-- plan block 99 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b099_7 : PairBlock :=
  ⟨.square (4859/41600) (23360576923076923/200000000000000000) (1659/1250) (100031602664659041/100000000000000000),
   ⟨(47/64), (1177/1600), (1000000000000000001/1000000000000000000), (21/50), (10911/200000), (12721054041090591/62500000000000000), (23509648652969803/250000000000000000), 1, 1202, (3924287356402823/15625000000000000), 20, [((47/128), (-346573590279972143/500000000000000000))]⟩,
   (4859/41600), 700, (0)⟩

theorem b099_7_check : b099_7.check r 254 = true := by decide +kernel

theorem b099_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23360576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4859/41600):ℚ)*ℓ)) (Real.exp (((4859/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (130) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4859/41600) (130) (1659/1250) (396019519771196874426390983/62500000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4859/41600) (130) (1659/1250) (396019519771196874426390983/62500000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s99_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_17 :=
  LocalHeight.absolute pe context job99 s99_17 b099_7 (4859/41600) (100031602664659041/100000000000000000) ⟨(23360576923076923/200000000000000000),(1659/1250),(70455861600185723/200000000000000000),(3941621740992358793/500000000000000000),(34133214297270691/200000000000000000)⟩ ⟨(4859/41600),0,(254326833513937327/200000000000000000),(1000000),(2)⟩
    b099_7_check rfl (b099_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_18 := job99.block.steps[18]'(by decide +kernel)
theorem s99_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_18 :=
  LocalHeight.absolute pe context job99 s99_18 b099_7 (4859/41600) (100031602664659041/100000000000000000) ⟨(23360576923076923/200000000000000000),(1659/1250),(196633941591416329/500000000000000000),(3941621740992358793/500000000000000000),(19052349411448059/100000000000000000)⟩ ⟨(4859/41600),0,(1343577930231021027/1000000000000000000),(1000000),(2)⟩
    b099_7_check rfl (b099_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_19 := job99.block.steps[19]'(by decide +kernel)
theorem s99_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_19 :=
  LocalHeight.absolute pe context job99 s99_19 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(537442763650787/12500000000000000),(1019987580520016171/125000000000000000),(1115767081316789/50000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(88850468106385081/200000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_20 := job99.block.steps[20]'(by decide +kernel)
theorem s99_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_20 :=
  LocalHeight.absolute pe context job99 s99_20 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(45388569056993937/1000000000000000000),(1019987580520016171/125000000000000000),(11778712694412117/500000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(91289717352440989/200000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_21 := job99.block.steps[21]'(by decide +kernel)
theorem s99_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_21 :=
  LocalHeight.absolute pe context job99 s99_21 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(12645472711187707/250000000000000000),(1019987580520016171/125000000000000000),(13126423065955397/500000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(240927378718569271/500000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_22 := job99.block.steps[22]'(by decide +kernel)
theorem s99_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_22 :=
  LocalHeight.absolute pe context job99 s99_22 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(56400464757219267/1000000000000000000),(1019987580520016171/125000000000000000),(29272783170247831/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(508815066311928393/1000000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_23 := job99.block.steps[23]'(by decide +kernel)
theorem s99_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_23 :=
  LocalHeight.absolute pe context job99 s99_23 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(14897842012101249/250000000000000000),(1019987580520016171/125000000000000000),(30928915270615921/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(104602073783690173/200000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_24 := job99.block.steps[24]'(by decide +kernel)
theorem s99_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_24 :=
  LocalHeight.absolute pe context job99 s99_24 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(7870349919026861/125000000000000000),(1019987580520016171/125000000000000000),(32678744424588991/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(537601702675448763/1000000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_25 := job99.block.steps[25]'(by decide +kernel)
theorem s99_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_25 :=
  LocalHeight.absolute pe context job99 s99_25 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(70288677927247731/1000000000000000000),(1019987580520016171/125000000000000000),(36480997756748831/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(56801696697864877/100000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_26 := job99.block.steps[26]'(by decide +kernel)
theorem s99_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_26 :=
  LocalHeight.absolute pe context job99 s99_26 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(78466940726747833/1000000000000000000),(1019987580520016171/125000000000000000),(2036282636866719/50000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(600153000204323693/1000000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_27 := job99.block.steps[27]'(by decide +kernel)
theorem s99_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_27 :=
  LocalHeight.absolute pe context job99 s99_27 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(82906273283527987/1000000000000000000),(1019987580520016171/125000000000000000),(43029740476941411/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(30844825834220769/50000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_28 := job99.block.steps[28]'(by decide +kernel)
theorem s99_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_28 :=
  LocalHeight.absolute pe context job99 s99_28 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(43798382389464069/500000000000000000),(1019987580520016171/125000000000000000),(22732091950186877/500000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(39631697268009373/62500000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_29 := job99.block.steps[29]'(by decide +kernel)
theorem s99_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_29 :=
  LocalHeight.absolute pe context job99 s99_29 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(97788866606331511/1000000000000000000),(1019987580520016171/125000000000000000),(50754054970176891/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(334991148522919149/500000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_30 := job99.block.steps[30]'(by decide +kernel)
theorem s99_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_30 :=
  LocalHeight.absolute pe context job99 s99_30 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(109166844874746411/1000000000000000000),(1019987580520016171/125000000000000000),(3541213482409173/62500000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(353943551893018109/500000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_31 := job99.block.steps[31]'(by decide +kernel)
theorem s99_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_31 :=
  LocalHeight.absolute pe context job99 s99_31 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(28835762522601623/250000000000000000),(1019987580520016171/125000000000000000),(59864969376149023/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(145527253344647663/200000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_32 := job99.block.steps[32]'(by decide +kernel)
theorem s99_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_32 :=
  LocalHeight.absolute pe context job99 s99_32 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(3808396226958409/31250000000000000),(1019987580520016171/125000000000000000),(63251879903063357/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(747936406552990281/1000000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_33 := job99.block.steps[33]'(by decide +kernel)
theorem s99_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_33 :=
  LocalHeight.absolute pe context job99 s99_33 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(136048403727962107/1000000000000000000),(1019987580520016171/125000000000000000),(70611393720425129/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(395125765998193103/500000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s99_34 := job99.block.steps[34]'(by decide +kernel)
theorem s99_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_34 :=
  LocalHeight.absolute pe context job99 s99_34 b099_0 (108282203166666666666666861187/962490880000000000000001664000) (100031602664659041/100000000000000000) ⟨(56251028148270177/500000000000000000),(1659/1250),(150433984925682577/1000000000000000000),(1019987580520016171/125000000000000000),(78077750619992411/1000000000000000000)⟩ ⟨(108282203166666666666666861187/962490880000000000000001664000),0,(103872746307444121/125000000000000000),(1000000),(2)⟩
    b099_0_check rfl (b099_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid99 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job99.block.steps, PrimeHeightJob r job99 s := by
  intro s hs
  change s∈[s99_0,s99_1,s99_2,s99_3,s99_4,s99_5,s99_6,s99_7,s99_8,s99_9,s99_10,s99_11,s99_12,s99_13,s99_14,s99_15,s99_16,s99_17,s99_18,s99_19,s99_20,s99_21,s99_22,s99_23,s99_24,s99_25,s99_26,s99_27,s99_28,s99_29,s99_30,s99_31,s99_32,s99_33,s99_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s99_0_paid pe
  · exact s99_1_paid pe
  · exact s99_2_paid pe
  · exact s99_3_paid pe
  · exact s99_4_paid pe
  · exact s99_5_paid pe
  · exact s99_6_paid pe
  · exact s99_7_paid pe
  · exact s99_8_paid pe
  · exact s99_9_paid pe
  · exact s99_10_paid pe
  · exact s99_11_paid pe
  · exact s99_12_paid pe
  · exact s99_13_paid pe
  · exact s99_14_paid pe
  · exact s99_15_paid pe
  · exact s99_16_paid pe
  · exact s99_17_paid pe
  · exact s99_18_paid pe
  · exact s99_19_paid pe
  · exact s99_20_paid pe
  · exact s99_21_paid pe
  · exact s99_22_paid pe
  · exact s99_23_paid pe
  · exact s99_24_paid pe
  · exact s99_25_paid pe
  · exact s99_26_paid pe
  · exact s99_27_paid pe
  · exact s99_28_paid pe
  · exact s99_29_paid pe
  · exact s99_30_paid pe
  · exact s99_31_paid pe
  · exact s99_32_paid pe
  · exact s99_33_paid pe
  · exact s99_34_paid pe
#print axioms paid99
def s103_0 := job103.block.steps[0]'(by decide +kernel)
theorem s103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_0 :=
  S8FlexTree.price_substep r job103 _ s103_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K0End3D2.paid pe)
def s103_1 := job103.block.steps[1]'(by decide +kernel)
theorem s103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_1 :=
  S8FlexTree.price_substep r job103 _ s103_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K0End3D2.paid pe)
def s103_2 := job103.block.steps[2]'(by decide +kernel)
theorem s103_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_2 :=
  S8FlexTree.price_substep r job103 _ s103_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K0End3D2.paid pe)
def s103_3 := job103.block.steps[3]'(by decide +kernel)
theorem s103_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_3 :=
  S8FlexTree.price_substep r job103 _ s103_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K0End3D2.paid pe)
def s103_4 := job103.block.steps[4]'(by decide +kernel)
theorem s103_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_4 :=
  S8FlexTree.price_substep r job103 _ s103_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K4End7D2.paid pe)
def s103_5 := job103.block.steps[5]'(by decide +kernel)
theorem s103_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_5 :=
  S8FlexTree.price_substep r job103 _ s103_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K4End7D2.paid pe)
def s103_6 := job103.block.steps[6]'(by decide +kernel)
theorem s103_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_6 :=
  S8FlexTree.price_substep r job103 _ s103_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K4End7D2.paid pe)
def s103_7 := job103.block.steps[7]'(by decide +kernel)
theorem s103_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_7 :=
  S8FlexTree.price_substep r job103 _ s103_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K4End7D2.paid pe)
def s103_8 := job103.block.steps[8]'(by decide +kernel)
theorem s103_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_8 :=
  S8FlexTree.price_substep r job103 _ s103_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K8End11D2.paid pe)
def s103_9 := job103.block.steps[9]'(by decide +kernel)
theorem s103_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_9 :=
  S8FlexTree.price_substep r job103 _ s103_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K8End11D2.paid pe)
def s103_10 := job103.block.steps[10]'(by decide +kernel)
theorem s103_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_10 :=
  S8FlexTree.price_substep r job103 _ s103_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K8End11D2.paid pe)
def s103_11 := job103.block.steps[11]'(by decide +kernel)
theorem s103_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_11 :=
  S8FlexTree.price_substep r job103 _ s103_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K8End11D2.paid pe)
def s103_12 := job103.block.steps[12]'(by decide +kernel)
theorem s103_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_12 :=
  S8FlexTree.price_substep r job103 _ s103_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K12End15D2.paid pe)
def s103_13 := job103.block.steps[13]'(by decide +kernel)
theorem s103_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_13 :=
  S8FlexTree.price_substep r job103 _ s103_13 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K12End15D2.paid pe)
def s103_14 := job103.block.steps[14]'(by decide +kernel)
theorem s103_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_14 :=
  S8FlexTree.price_substep r job103 _ s103_14 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K12End15D2.paid pe)
def s103_15 := job103.block.steps[15]'(by decide +kernel)
theorem s103_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_15 :=
  S8FlexTree.price_substep r job103 _ s103_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K12End15D2.paid pe)
def s103_16 := job103.block.steps[16]'(by decide +kernel)
theorem s103_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_16 :=
  S8FlexTree.price_substep r job103 _ s103_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K16End19D2.paid pe)
def s103_17 := job103.block.steps[17]'(by decide +kernel)
theorem s103_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_17 :=
  S8FlexTree.price_substep r job103 _ s103_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K16End19D2.paid pe)
def s103_18 := job103.block.steps[18]'(by decide +kernel)
theorem s103_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_18 :=
  S8FlexTree.price_substep r job103 _ s103_18 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K16End19D2.paid pe)
def s103_19 := job103.block.steps[19]'(by decide +kernel)
theorem s103_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_19 :=
  S8FlexTree.price_substep r job103 _ s103_19 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K16End19D2.paid pe)
def s103_20 := job103.block.steps[20]'(by decide +kernel)
theorem s103_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_20 :=
  S8FlexTree.price_substep r job103 _ s103_20 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K20End23D2.paid pe)
def s103_21 := job103.block.steps[21]'(by decide +kernel)
theorem s103_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_21 :=
  S8FlexTree.price_substep r job103 _ s103_21 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K20End23D2.paid pe)
def s103_22 := job103.block.steps[22]'(by decide +kernel)
theorem s103_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_22 :=
  S8FlexTree.price_substep r job103 _ s103_22 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K20End23D2.paid pe)
def s103_23 := job103.block.steps[23]'(by decide +kernel)
theorem s103_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_23 :=
  S8FlexTree.price_substep r job103 _ s103_23 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K20End23D2.paid pe)
def s103_24 := job103.block.steps[24]'(by decide +kernel)
theorem s103_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_24 :=
  S8FlexTree.price_substep r job103 _ s103_24 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K24End27D2.paid pe)
def s103_25 := job103.block.steps[25]'(by decide +kernel)
theorem s103_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_25 :=
  S8FlexTree.price_substep r job103 _ s103_25 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K24End27D2.paid pe)
def s103_26 := job103.block.steps[26]'(by decide +kernel)
theorem s103_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_26 :=
  S8FlexTree.price_substep r job103 _ s103_26 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K24End27D2.paid pe)
def s103_27 := job103.block.steps[27]'(by decide +kernel)
theorem s103_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_27 :=
  S8FlexTree.price_substep r job103 _ s103_27 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K24End27D2.paid pe)
def s103_28 := job103.block.steps[28]'(by decide +kernel)
theorem s103_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_28 :=
  S8FlexTree.price_substep r job103 _ s103_28 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K28End31D2.paid pe)
def s103_29 := job103.block.steps[29]'(by decide +kernel)
theorem s103_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_29 :=
  S8FlexTree.price_substep r job103 _ s103_29 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K28End31D2.paid pe)
def s103_30 := job103.block.steps[30]'(by decide +kernel)
theorem s103_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_30 :=
  S8FlexTree.price_substep r job103 _ s103_30 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K28End31D2.paid pe)
def s103_31 := job103.block.steps[31]'(by decide +kernel)
theorem s103_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_31 :=
  S8FlexTree.price_substep r job103 _ s103_31 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K28End31D2.paid pe)
def s103_32 := job103.block.steps[32]'(by decide +kernel)
theorem s103_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_32 :=
  S8FlexTree.price_substep r job103 _ s103_32 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K32End34D2.paid pe)
def s103_33 := job103.block.steps[33]'(by decide +kernel)
theorem s103_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_33 :=
  S8FlexTree.price_substep r job103 _ s103_33 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K32End34D2.paid pe)
def s103_34 := job103.block.steps[34]'(by decide +kernel)
theorem s103_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_34 :=
  S8FlexTree.price_substep r job103 _ s103_34 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ103K32End34D2.paid pe)
theorem paid103 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job103.block.steps, PrimeHeightJob r job103 s := by
  intro s hs
  change s∈[s103_0,s103_1,s103_2,s103_3,s103_4,s103_5,s103_6,s103_7,s103_8,s103_9,s103_10,s103_11,s103_12,s103_13,s103_14,s103_15,s103_16,s103_17,s103_18,s103_19,s103_20,s103_21,s103_22,s103_23,s103_24,s103_25,s103_26,s103_27,s103_28,s103_29,s103_30,s103_31,s103_32,s103_33,s103_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s103_0_paid pe
  · exact s103_1_paid pe
  · exact s103_2_paid pe
  · exact s103_3_paid pe
  · exact s103_4_paid pe
  · exact s103_5_paid pe
  · exact s103_6_paid pe
  · exact s103_7_paid pe
  · exact s103_8_paid pe
  · exact s103_9_paid pe
  · exact s103_10_paid pe
  · exact s103_11_paid pe
  · exact s103_12_paid pe
  · exact s103_13_paid pe
  · exact s103_14_paid pe
  · exact s103_15_paid pe
  · exact s103_16_paid pe
  · exact s103_17_paid pe
  · exact s103_18_paid pe
  · exact s103_19_paid pe
  · exact s103_20_paid pe
  · exact s103_21_paid pe
  · exact s103_22_paid pe
  · exact s103_23_paid pe
  · exact s103_24_paid pe
  · exact s103_25_paid pe
  · exact s103_26_paid pe
  · exact s103_27_paid pe
  · exact s103_28_paid pe
  · exact s103_29_paid pe
  · exact s103_30_paid pe
  · exact s103_31_paid pe
  · exact s103_32_paid pe
  · exact s103_33_paid pe
  · exact s103_34_paid pe
#print axioms paid103
def s104_0 := job104.block.steps[0]'(by decide +kernel)
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 :=
  S8FlexTree.price_substep r job104 _ s104_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K0End3D2.paid pe)
def s104_1 := job104.block.steps[1]'(by decide +kernel)
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 :=
  S8FlexTree.price_substep r job104 _ s104_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K0End3D2.paid pe)
def s104_2 := job104.block.steps[2]'(by decide +kernel)
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 :=
  S8FlexTree.price_substep r job104 _ s104_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K0End3D2.paid pe)
def s104_3 := job104.block.steps[3]'(by decide +kernel)
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 :=
  S8FlexTree.price_substep r job104 _ s104_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K0End3D2.paid pe)
def s104_4 := job104.block.steps[4]'(by decide +kernel)
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 :=
  S8FlexTree.price_substep r job104 _ s104_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K4End7D2.paid pe)
def s104_5 := job104.block.steps[5]'(by decide +kernel)
theorem s104_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_5 :=
  S8FlexTree.price_substep r job104 _ s104_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K4End7D2.paid pe)
def s104_6 := job104.block.steps[6]'(by decide +kernel)
theorem s104_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_6 :=
  S8FlexTree.price_substep r job104 _ s104_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K4End7D2.paid pe)
def s104_7 := job104.block.steps[7]'(by decide +kernel)
theorem s104_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_7 :=
  S8FlexTree.price_substep r job104 _ s104_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K4End7D2.paid pe)
def s104_8 := job104.block.steps[8]'(by decide +kernel)
theorem s104_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_8 :=
  S8FlexTree.price_substep r job104 _ s104_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K8End11D2.paid pe)
def s104_9 := job104.block.steps[9]'(by decide +kernel)
theorem s104_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_9 :=
  S8FlexTree.price_substep r job104 _ s104_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K8End11D2.paid pe)
def s104_10 := job104.block.steps[10]'(by decide +kernel)
theorem s104_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_10 :=
  S8FlexTree.price_substep r job104 _ s104_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K8End11D2.paid pe)
def s104_11 := job104.block.steps[11]'(by decide +kernel)
theorem s104_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_11 :=
  S8FlexTree.price_substep r job104 _ s104_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K8End11D2.paid pe)
def s104_12 := job104.block.steps[12]'(by decide +kernel)
theorem s104_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_12 :=
  S8FlexTree.price_substep r job104 _ s104_12 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K12End15D2.paid pe)
def s104_13 := job104.block.steps[13]'(by decide +kernel)
theorem s104_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_13 :=
  S8FlexTree.price_substep r job104 _ s104_13 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K12End15D2.paid pe)
def s104_14 := job104.block.steps[14]'(by decide +kernel)
theorem s104_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_14 :=
  S8FlexTree.price_substep r job104 _ s104_14 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K12End15D2.paid pe)
def s104_15 := job104.block.steps[15]'(by decide +kernel)
theorem s104_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_15 :=
  S8FlexTree.price_substep r job104 _ s104_15 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K12End15D2.paid pe)
def s104_16 := job104.block.steps[16]'(by decide +kernel)
theorem s104_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_16 :=
  S8FlexTree.price_substep r job104 _ s104_16 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K16End19D2.paid pe)
def s104_17 := job104.block.steps[17]'(by decide +kernel)
theorem s104_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_17 :=
  S8FlexTree.price_substep r job104 _ s104_17 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K16End19D2.paid pe)
def s104_18 := job104.block.steps[18]'(by decide +kernel)
theorem s104_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_18 :=
  S8FlexTree.price_substep r job104 _ s104_18 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K16End19D2.paid pe)
def s104_19 := job104.block.steps[19]'(by decide +kernel)
theorem s104_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_19 :=
  S8FlexTree.price_substep r job104 _ s104_19 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K16End19D2.paid pe)
def s104_20 := job104.block.steps[20]'(by decide +kernel)
theorem s104_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_20 :=
  S8FlexTree.price_substep r job104 _ s104_20 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K20End23D2.paid pe)
def s104_21 := job104.block.steps[21]'(by decide +kernel)
theorem s104_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_21 :=
  S8FlexTree.price_substep r job104 _ s104_21 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K20End23D2.paid pe)
def s104_22 := job104.block.steps[22]'(by decide +kernel)
theorem s104_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_22 :=
  S8FlexTree.price_substep r job104 _ s104_22 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K20End23D2.paid pe)
def s104_23 := job104.block.steps[23]'(by decide +kernel)
theorem s104_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_23 :=
  S8FlexTree.price_substep r job104 _ s104_23 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K20End23D2.paid pe)
def s104_24 := job104.block.steps[24]'(by decide +kernel)
theorem s104_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_24 :=
  S8FlexTree.price_substep r job104 _ s104_24 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K24End27D2.paid pe)
def s104_25 := job104.block.steps[25]'(by decide +kernel)
theorem s104_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_25 :=
  S8FlexTree.price_substep r job104 _ s104_25 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K24End27D2.paid pe)
def s104_26 := job104.block.steps[26]'(by decide +kernel)
theorem s104_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_26 :=
  S8FlexTree.price_substep r job104 _ s104_26 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K24End27D2.paid pe)
def s104_27 := job104.block.steps[27]'(by decide +kernel)
theorem s104_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_27 :=
  S8FlexTree.price_substep r job104 _ s104_27 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K24End27D2.paid pe)
def s104_28 := job104.block.steps[28]'(by decide +kernel)
theorem s104_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_28 :=
  S8FlexTree.price_substep r job104 _ s104_28 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K28End31D2.paid pe)
def s104_29 := job104.block.steps[29]'(by decide +kernel)
theorem s104_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_29 :=
  S8FlexTree.price_substep r job104 _ s104_29 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K28End31D2.paid pe)
def s104_30 := job104.block.steps[30]'(by decide +kernel)
theorem s104_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_30 :=
  S8FlexTree.price_substep r job104 _ s104_30 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K28End31D2.paid pe)
def s104_31 := job104.block.steps[31]'(by decide +kernel)
theorem s104_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_31 :=
  S8FlexTree.price_substep r job104 _ s104_31 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K28End31D2.paid pe)
def s104_32 := job104.block.steps[32]'(by decide +kernel)
theorem s104_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_32 :=
  S8FlexTree.price_substep r job104 _ s104_32 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K32End35D2.paid pe)
def s104_33 := job104.block.steps[33]'(by decide +kernel)
theorem s104_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_33 :=
  S8FlexTree.price_substep r job104 _ s104_33 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K32End35D2.paid pe)
def s104_34 := job104.block.steps[34]'(by decide +kernel)
theorem s104_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_34 :=
  S8FlexTree.price_substep r job104 _ s104_34 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K32End35D2.paid pe)
def s104_35 := job104.block.steps[35]'(by decide +kernel)
theorem s104_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_35 :=
  S8FlexTree.price_substep r job104 _ s104_35 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ104K32End35D2.paid pe)
theorem paid104 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job104.block.steps, PrimeHeightJob r job104 s := by
  intro s hs
  change s∈[s104_0,s104_1,s104_2,s104_3,s104_4,s104_5,s104_6,s104_7,s104_8,s104_9,s104_10,s104_11,s104_12,s104_13,s104_14,s104_15,s104_16,s104_17,s104_18,s104_19,s104_20,s104_21,s104_22,s104_23,s104_24,s104_25,s104_26,s104_27,s104_28,s104_29,s104_30,s104_31,s104_32,s104_33,s104_34,s104_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s104_0_paid pe
  · exact s104_1_paid pe
  · exact s104_2_paid pe
  · exact s104_3_paid pe
  · exact s104_4_paid pe
  · exact s104_5_paid pe
  · exact s104_6_paid pe
  · exact s104_7_paid pe
  · exact s104_8_paid pe
  · exact s104_9_paid pe
  · exact s104_10_paid pe
  · exact s104_11_paid pe
  · exact s104_12_paid pe
  · exact s104_13_paid pe
  · exact s104_14_paid pe
  · exact s104_15_paid pe
  · exact s104_16_paid pe
  · exact s104_17_paid pe
  · exact s104_18_paid pe
  · exact s104_19_paid pe
  · exact s104_20_paid pe
  · exact s104_21_paid pe
  · exact s104_22_paid pe
  · exact s104_23_paid pe
  · exact s104_24_paid pe
  · exact s104_25_paid pe
  · exact s104_26_paid pe
  · exact s104_27_paid pe
  · exact s104_28_paid pe
  · exact s104_29_paid pe
  · exact s104_30_paid pe
  · exact s104_31_paid pe
  · exact s104_32_paid pe
  · exact s104_33_paid pe
  · exact s104_34_paid pe
  · exact s104_35_paid pe
#print axioms paid104
def s105_0 := job105.block.steps[0]'(by decide +kernel)
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 :=
  S8FlexTree.price_substep r job105 _ s105_0 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K0End3D2.paid pe)
def s105_1 := job105.block.steps[1]'(by decide +kernel)
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 :=
  S8FlexTree.price_substep r job105 _ s105_1 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K0End3D2.paid pe)
def s105_2 := job105.block.steps[2]'(by decide +kernel)
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 :=
  S8FlexTree.price_substep r job105 _ s105_2 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K0End3D2.paid pe)
def s105_3 := job105.block.steps[3]'(by decide +kernel)
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 :=
  S8FlexTree.price_substep r job105 _ s105_3 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K0End3D2.paid pe)
def s105_4 := job105.block.steps[4]'(by decide +kernel)
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 :=
  S8FlexTree.price_substep r job105 _ s105_4 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K4End7D2.paid pe)
def s105_5 := job105.block.steps[5]'(by decide +kernel)
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 :=
  S8FlexTree.price_substep r job105 _ s105_5 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K4End7D2.paid pe)
def s105_6 := job105.block.steps[6]'(by decide +kernel)
theorem s105_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_6 :=
  S8FlexTree.price_substep r job105 _ s105_6 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K4End7D2.paid pe)
def s105_7 := job105.block.steps[7]'(by decide +kernel)
theorem s105_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_7 :=
  S8FlexTree.price_substep r job105 _ s105_7 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K4End7D2.paid pe)
def s105_8 := job105.block.steps[8]'(by decide +kernel)
theorem s105_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_8 :=
  S8FlexTree.price_substep r job105 _ s105_8 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K8End11D2.paid pe)
def s105_9 := job105.block.steps[9]'(by decide +kernel)
theorem s105_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_9 :=
  S8FlexTree.price_substep r job105 _ s105_9 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K8End11D2.paid pe)
def s105_10 := job105.block.steps[10]'(by decide +kernel)
theorem s105_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_10 :=
  S8FlexTree.price_substep r job105 _ s105_10 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K8End11D2.paid pe)
def s105_11 := job105.block.steps[11]'(by decide +kernel)
theorem s105_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_11 :=
  S8FlexTree.price_substep r job105 _ s105_11 context.adm context.deg (by decide +kernel) (Dyadic250PriceJ105K8End11D2.paid pe)
def s105_12 := job105.block.steps[12]'(by decide +kernel)
theorem s105_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_12 :=
  S8FlexTree.price_substep r job105 _ s105_12 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K12End15PureD2.paid pe)
def s105_13 := job105.block.steps[13]'(by decide +kernel)
theorem s105_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_13 :=
  S8FlexTree.price_substep r job105 _ s105_13 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K12End15PureD2.paid pe)
def s105_14 := job105.block.steps[14]'(by decide +kernel)
theorem s105_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_14 :=
  S8FlexTree.price_substep r job105 _ s105_14 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K12End15PureD2.paid pe)
def s105_15 := job105.block.steps[15]'(by decide +kernel)
theorem s105_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_15 :=
  S8FlexTree.price_substep r job105 _ s105_15 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K12End15PureD2.paid pe)
def s105_16 := job105.block.steps[16]'(by decide +kernel)
theorem s105_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_16 :=
  S8FlexTree.price_substep r job105 _ s105_16 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K16End19PureD2.paid pe)
def s105_17 := job105.block.steps[17]'(by decide +kernel)
theorem s105_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_17 :=
  S8FlexTree.price_substep r job105 _ s105_17 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K16End19PureD2.paid pe)
def s105_18 := job105.block.steps[18]'(by decide +kernel)
theorem s105_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_18 :=
  S8FlexTree.price_substep r job105 _ s105_18 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K16End19PureD2.paid pe)
def s105_19 := job105.block.steps[19]'(by decide +kernel)
theorem s105_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_19 :=
  S8FlexTree.price_substep r job105 _ s105_19 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K16End19PureD2.paid pe)
def s105_20 := job105.block.steps[20]'(by decide +kernel)
theorem s105_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_20 :=
  S8FlexTree.price_substep r job105 _ s105_20 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K20End23PureD2.paid pe)
def s105_21 := job105.block.steps[21]'(by decide +kernel)
theorem s105_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_21 :=
  S8FlexTree.price_substep r job105 _ s105_21 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K20End23PureD2.paid pe)
def s105_22 := job105.block.steps[22]'(by decide +kernel)
theorem s105_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_22 :=
  S8FlexTree.price_substep r job105 _ s105_22 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K20End23PureD2.paid pe)
def s105_23 := job105.block.steps[23]'(by decide +kernel)
theorem s105_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_23 :=
  S8FlexTree.price_substep r job105 _ s105_23 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K20End23PureD2.paid pe)
def s105_24 := job105.block.steps[24]'(by decide +kernel)
theorem s105_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_24 :=
  S8FlexTree.price_substep r job105 _ s105_24 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K24End27PureD2.paid pe)
def s105_25 := job105.block.steps[25]'(by decide +kernel)
theorem s105_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_25 :=
  S8FlexTree.price_substep r job105 _ s105_25 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K24End27PureD2.paid pe)
def s105_26 := job105.block.steps[26]'(by decide +kernel)
theorem s105_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_26 :=
  S8FlexTree.price_substep r job105 _ s105_26 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K24End27PureD2.paid pe)
def s105_27 := job105.block.steps[27]'(by decide +kernel)
theorem s105_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_27 :=
  S8FlexTree.price_substep r job105 _ s105_27 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K24End27PureD2.paid pe)
def s105_28 := job105.block.steps[28]'(by decide +kernel)
theorem s105_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_28 :=
  S8FlexTree.price_substep r job105 _ s105_28 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K28End31PureD2.paid pe)
def s105_29 := job105.block.steps[29]'(by decide +kernel)
theorem s105_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_29 :=
  S8FlexTree.price_substep r job105 _ s105_29 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K28End31PureD2.paid pe)
def s105_30 := job105.block.steps[30]'(by decide +kernel)
theorem s105_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_30 :=
  S8FlexTree.price_substep r job105 _ s105_30 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K28End31PureD2.paid pe)
def s105_31 := job105.block.steps[31]'(by decide +kernel)
theorem s105_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_31 :=
  S8FlexTree.price_substep r job105 _ s105_31 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K28End31PureD2.paid pe)
def s105_32 := job105.block.steps[32]'(by decide +kernel)
theorem s105_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_32 :=
  S8FlexTree.price_substep r job105 _ s105_32 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K32End35PureD2.paid pe)
def s105_33 := job105.block.steps[33]'(by decide +kernel)
theorem s105_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_33 :=
  S8FlexTree.price_substep r job105 _ s105_33 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K32End35PureD2.paid pe)
def s105_34 := job105.block.steps[34]'(by decide +kernel)
theorem s105_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_34 :=
  S8FlexTree.price_substep r job105 _ s105_34 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K32End35PureD2.paid pe)
def s105_35 := job105.block.steps[35]'(by decide +kernel)
theorem s105_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_35 :=
  S8FlexTree.price_substep r job105 _ s105_35 context.adm context.deg (by decide +kernel) (ActualCoupon250J105K32End35PureD2.paid pe)
theorem paid105 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job105.block.steps, PrimeHeightJob r job105 s := by
  intro s hs
  change s∈[s105_0,s105_1,s105_2,s105_3,s105_4,s105_5,s105_6,s105_7,s105_8,s105_9,s105_10,s105_11,s105_12,s105_13,s105_14,s105_15,s105_16,s105_17,s105_18,s105_19,s105_20,s105_21,s105_22,s105_23,s105_24,s105_25,s105_26,s105_27,s105_28,s105_29,s105_30,s105_31,s105_32,s105_33,s105_34,s105_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s105_0_paid pe
  · exact s105_1_paid pe
  · exact s105_2_paid pe
  · exact s105_3_paid pe
  · exact s105_4_paid pe
  · exact s105_5_paid pe
  · exact s105_6_paid pe
  · exact s105_7_paid pe
  · exact s105_8_paid pe
  · exact s105_9_paid pe
  · exact s105_10_paid pe
  · exact s105_11_paid pe
  · exact s105_12_paid pe
  · exact s105_13_paid pe
  · exact s105_14_paid pe
  · exact s105_15_paid pe
  · exact s105_16_paid pe
  · exact s105_17_paid pe
  · exact s105_18_paid pe
  · exact s105_19_paid pe
  · exact s105_20_paid pe
  · exact s105_21_paid pe
  · exact s105_22_paid pe
  · exact s105_23_paid pe
  · exact s105_24_paid pe
  · exact s105_25_paid pe
  · exact s105_26_paid pe
  · exact s105_27_paid pe
  · exact s105_28_paid pe
  · exact s105_29_paid pe
  · exact s105_30_paid pe
  · exact s105_31_paid pe
  · exact s105_32_paid pe
  · exact s105_33_paid pe
  · exact s105_34_paid pe
  · exact s105_35_paid pe
#print axioms paid105
end
end ClosedCusp.Dyadic250.Exec
