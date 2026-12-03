import S8.RealRows.Dyadic237Plan
import S8.RealRows.Bank293Row237Block0
import S8.RealRows.Bank293Row237Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row237Block2
import CapsGroup109
import CapsGroup113
import CapsGroup97
import Caps73u10
import S8.RealRows.CommonWheel237All
import Caps73u4
import Caps67u4
import CapsGroup127
import Caps67u1
import S8.RealRows.Bank293Row237Block3
import S8.RealRows.Dyadic237Prices003
import S8.RealRows.Dyadic237Prices004
import S8.RealRows.Dyadic237Pure000
import S8.RealRows.Dyadic237Pure008
import S8.RealRows.Dyadic237Pure016
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s63_0 := job63.block.steps[0]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_0 : PairBlock :=
  ⟨.square (4963/41600) (23860576923076923/200000000000000000) (1659/1250) (500240318204760893/500000000000000000),
   ⟨(364743853469/500000000000), (1169/1600), (1000000000000000001/1000000000000000000), (21/50), (11161/200000), (29949891128373093/250000000000000000), (101016702957208969/1000000000000000000), 1, 970, (274146350015655361/1000000000000000000), 20, [((364743853469/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (4963/41600), 700, (0)⟩

theorem b063_0_check : b063_0.check r 240 = true := by decide +kernel

theorem b063_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23860576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4963/41600):ℚ)*ℓ)) (Real.exp (((4963/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4963/41600) (3081/25) (1659/1250) (7439419182892749084530948053/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4963/41600) (3081/25) (1659/1250) (7439419182892749084530948053/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_0 :=
  LocalHeight.absolute pe context job63 s63_0 b063_0 (4963/41600) (500240318204760893/500000000000000000) ⟨(23860576923076923/200000000000000000),(1659/1250),(57287728424169063/200000000000000000),(7696007696007696031/1000000000000000000),(34778785685742671/250000000000000000)⟩ ⟨(4963/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_0_check rfl (b063_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_1 := job63.block.steps[1]'(by decide +kernel)
theorem s63_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_1 :=
  LocalHeight.absolute pe context job63 s63_1 b063_0 (4963/41600) (500240318204760893/500000000000000000) ⟨(23860576923076923/200000000000000000),(1659/1250),(39729055950336463/125000000000000000),(7696007696007696031/1000000000000000000),(19295278209155809/125000000000000000)⟩ ⟨(4963/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_0_check rfl (b063_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_2 := job63.block.steps[2]'(by decide +kernel)
theorem s63_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_2 :=
  LocalHeight.absolute pe context job63 s63_2 b063_0 (4963/41600) (500240318204760893/500000000000000000) ⟨(23860576923076923/200000000000000000),(1659/1250),(70533405689375953/200000000000000000),(7696007696007696031/1000000000000000000),(171280395828816099/1000000000000000000)⟩ ⟨(4963/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_0_check rfl (b063_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_3 := job63.block.steps[3]'(by decide +kernel)
theorem s63_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_3 :=
  LocalHeight.absolute pe context job63 s63_3 b063_0 (4963/41600) (500240318204760893/500000000000000000) ⟨(23860576923076923/200000000000000000),(1659/1250),(74298178590042781/200000000000000000),(7696007696007696031/1000000000000000000),(180422614134162183/1000000000000000000)⟩ ⟨(4963/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_0_check rfl (b063_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_4 := job63.block.steps[4]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_1 : PairBlock :=
  ⟨.square (4937/41600) (23735576923076923/200000000000000000) (1659/1250) (500240318204760893/500000000000000000),
   ⟨(1169/1600), (1171/1600), (1000000000000000001/1000000000000000000), (21/50), (13873/250000), (650702536860513/6250000000000000), (2558099154379829/25000000000000000), 1, 933, (69741231703280711/250000000000000000), 20, [((1169/3200), (-346573590279972143/500000000000000000))]⟩,
   (4937/41600), 700, (0)⟩

theorem b063_1_check : b063_1.check r 240 = true := by decide +kernel

theorem b063_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23735576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4937/41600):ℚ)*ℓ)) (Real.exp (((4937/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4937/41600) (3081/25) (1659/1250) (1526579888957186468651194723/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4937/41600) (3081/25) (1659/1250) (1526579888957186468651194723/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_4 :=
  LocalHeight.absolute pe context job63 s63_4 b063_1 (4937/41600) (500240318204760893/500000000000000000) ⟨(23735576923076923/200000000000000000),(1659/1250),(57287728424169063/200000000000000000),(3866602223296278407/500000000000000000),(140461744616270891/1000000000000000000)⟩ ⟨(4937/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_1_check rfl (b063_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_5 := job63.block.steps[5]'(by decide +kernel)
theorem s63_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_5 :=
  LocalHeight.absolute pe context job63 s63_5 b063_1 (4937/41600) (500240318204760893/500000000000000000) ⟨(23735576923076923/200000000000000000),(1659/1250),(39729055950336463/125000000000000000),(3866602223296278407/500000000000000000),(155856415724450557/1000000000000000000)⟩ ⟨(4937/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_1_check rfl (b063_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_6 := job63.block.steps[6]'(by decide +kernel)
theorem s63_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_6 :=
  LocalHeight.absolute pe context job63 s63_6 b063_1 (4937/41600) (500240318204760893/500000000000000000) ⟨(23735576923076923/200000000000000000),(1659/1250),(70533405689375953/200000000000000000),(3866602223296278407/500000000000000000),(17293834978936249/100000000000000000)⟩ ⟨(4937/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_1_check rfl (b063_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_7 := job63.block.steps[7]'(by decide +kernel)
theorem s63_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_7 :=
  LocalHeight.absolute pe context job63 s63_7 b063_1 (4937/41600) (500240318204760893/500000000000000000) ⟨(23735576923076923/200000000000000000),(1659/1250),(74298178590042781/200000000000000000),(3866602223296278407/500000000000000000),(182169062618405711/1000000000000000000)⟩ ⟨(4937/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_1_check rfl (b063_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_8 := job63.block.steps[8]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_2 : PairBlock :=
  ⟨.square (4911/41600) (23610576923076923/200000000000000000) (1659/1250) (500240318204760893/500000000000000000),
   ⟨(1171/1600), (1173/1600), (1000000000000000001/1000000000000000000), (21/50), (2759/50000), (22068333040334193/250000000000000000), (103643888986555269/1000000000000000000), 1, 898, (28392182893457783/100000000000000000), 20, [((1171/3200), (-346573590279972143/500000000000000000))]⟩,
   (4911/41600), 700, (0)⟩

theorem b063_2_check : b063_2.check r 240 = true := by decide +kernel

theorem b063_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23610576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4911/41600):ℚ)*ℓ)) (Real.exp (((4911/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4911/41600) (3081/25) (1659/1250) (62651293066735444188322029/8000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4911/41600) (3081/25) (1659/1250) (62651293066735444188322029/8000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_8 :=
  LocalHeight.absolute pe context job63 s63_8 b063_2 (4911/41600) (500240318204760893/500000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(57287728424169063/200000000000000000),(971345313258863529/125000000000000000),(4432124803925989/31250000000000000)⟩ ⟨(4911/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_2_check rfl (b063_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_9 := job63.block.steps[9]'(by decide +kernel)
theorem s63_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_9 :=
  LocalHeight.absolute pe context job63 s63_9 b063_2 (4911/41600) (500240318204760893/500000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(39729055950336463/125000000000000000),(971345313258863529/125000000000000000),(157372406357725263/1000000000000000000)⟩ ⟨(4911/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_2_check rfl (b063_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_10 := job63.block.steps[10]'(by decide +kernel)
theorem s63_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_10 :=
  LocalHeight.absolute pe context job63 s63_10 b063_2 (4911/41600) (500240318204760893/500000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(70533405689375953/200000000000000000),(971345313258863529/125000000000000000),(34924098737138373/200000000000000000)⟩ ⟨(4911/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_2_check rfl (b063_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_11 := job63.block.steps[11]'(by decide +kernel)
theorem s63_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_11 :=
  LocalHeight.absolute pe context job63 s63_11 b063_2 (4911/41600) (500240318204760893/500000000000000000) ⟨(23610576923076923/200000000000000000),(1659/1250),(74298178590042781/200000000000000000),(971345313258863529/125000000000000000),(22992624024276999/125000000000000000)⟩ ⟨(4911/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_2_check rfl (b063_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_12 := job63.block.steps[12]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_3 : PairBlock :=
  ⟨.square (977/8320) (23485576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1173/1600), (47/64), (1000000000000000001/1000000000000000000), (21/50), (54867/1000000), (9022273834978869/125000000000000000), (52492575388340377/500000000000000000), 1, 864, (36144735015767243/125000000000000000), 20, [((1173/3200), (-346573590279972143/500000000000000000))]⟩,
   (977/8320), 700, (0)⟩

theorem b063_3_check : b063_3.check r 240 = true := by decide +kernel

theorem b063_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23485576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((977/8320):ℚ)*ℓ)) (Real.exp (((977/8320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (977/8320) (3081/25) (6633/5000) (4017543308050442701083101139/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (977/8320) (3081/25) (6633/5000) (4017543308050442701083101139/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_12 :=
  LocalHeight.absolute pe context job63 s63_12 b063_3 (977/8320) (500240318204760893/500000000000000000) ⟨(23485576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(7808980327376482979/1000000000000000000),(143225152481597387/1000000000000000000)⟩ ⟨(977/8320),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_3_check rfl (b063_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_13 := job63.block.steps[13]'(by decide +kernel)
theorem s63_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_13 :=
  LocalHeight.absolute pe context job63 s63_13 b063_3 (977/8320) (500240318204760893/500000000000000000) ⟨(23485576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(7808980327376482979/1000000000000000000),(158922694348934137/1000000000000000000)⟩ ⟨(977/8320),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_3_check rfl (b063_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_14 := job63.block.steps[14]'(by decide +kernel)
theorem s63_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_14 :=
  LocalHeight.absolute pe context job63 s63_14 b063_3 (977/8320) (500240318204760893/500000000000000000) ⟨(23485576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(7808980327376482979/1000000000000000000),(44085173486496849/250000000000000000)⟩ ⟨(977/8320),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_3_check rfl (b063_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_15 := job63.block.steps[15]'(by decide +kernel)
theorem s63_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_15 :=
  LocalHeight.absolute pe context job63 s63_15 b063_3 (977/8320) (500240318204760893/500000000000000000) ⟨(23485576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(7808980327376482979/1000000000000000000),(185753009420676479/1000000000000000000)⟩ ⟨(977/8320),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_3_check rfl (b063_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_16 := job63.block.steps[16]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_4 : PairBlock :=
  ⟨.square (4859/41600) (23360576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(47/64), (1177/1600), (1000000000000000001/1000000000000000000), (21/50), (10911/200000), (6990897894265587/125000000000000000), (53169700701911471/500000000000000000), 1, 831, (294689543508226959/1000000000000000000), 20, [((47/128), (-346573590279972143/500000000000000000))]⟩,
   (4859/41600), 700, (0)⟩

theorem b063_4_check : b063_4.check r 240 = true := by decide +kernel

theorem b063_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23360576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4859/41600):ℚ)*ℓ)) (Real.exp (((4859/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4859/41600) (3081/25) (6633/5000) (8244058664132880740205130703/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4859/41600) (3081/25) (6633/5000) (8244058664132880740205130703/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_16 :=
  LocalHeight.absolute pe context job63 s63_16 b063_4 (4859/41600) (500240318204760893/500000000000000000) ⟨(23360576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(7847279861163510173/1000000000000000000),(14463201839969671/100000000000000000)⟩ ⟨(4859/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_4_check rfl (b063_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_17 := job63.block.steps[17]'(by decide +kernel)
theorem s63_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_17 :=
  LocalHeight.absolute pe context job63 s63_17 b063_4 (4859/41600) (500240318204760893/500000000000000000) ⟨(23360576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(7847279861163510173/1000000000000000000),(80241876705831187/500000000000000000)⟩ ⟨(4859/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_4_check rfl (b063_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_18 := job63.block.steps[18]'(by decide +kernel)
theorem s63_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_18 :=
  LocalHeight.absolute pe context job63 s63_18 b063_4 (4859/41600) (500240318204760893/500000000000000000) ⟨(23360576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(7847279861163510173/1000000000000000000),(178072845792140741/1000000000000000000)⟩ ⟨(4859/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_4_check rfl (b063_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_19 := job63.block.steps[19]'(by decide +kernel)
theorem s63_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_19 :=
  LocalHeight.absolute pe context job63 s63_19 b063_4 (4859/41600) (500240318204760893/500000000000000000) ⟨(23360576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(7847279861163510173/1000000000000000000),(37515523231552831/200000000000000000)⟩ ⟨(4859/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_4_check rfl (b063_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_20 := job63.block.steps[20]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_5 : PairBlock :=
  ⟨.square (4833/41600) (23235576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1177/1600), (1179/1600), (1000000000000000001/1000000000000000000), (21/50), (27121/500000), (9853362054065673/250000000000000000), (107715545981978109/1000000000000000000), 1, 800, (300343404499348271/1000000000000000000), 20, [((1177/3200), (-346573590279972143/500000000000000000))]⟩,
   (4833/41600), 700, (0)⟩

theorem b063_5_check : b063_5.check r 240 = true := by decide +kernel

theorem b063_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23235576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4833/41600):ℚ)*ℓ)) (Real.exp (((4833/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4833/41600) (3081/25) (6633/5000) (8458465540555049377975648601/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4833/41600) (3081/25) (6633/5000) (8458465540555049377975648601/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_20 :=
  LocalHeight.absolute pe context job63 s63_20 b063_5 (4833/41600) (500240318204760893/500000000000000000) ⟨(23235576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(1971489232635729457/250000000000000000),(18257464442440579/125000000000000000)⟩ ⟨(4833/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_21 := job63.block.steps[21]'(by decide +kernel)
theorem s63_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_21 :=
  LocalHeight.absolute pe context job63 s63_21 b063_5 (4833/41600) (500240318204760893/500000000000000000) ⟨(23235576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(1971489232635729457/250000000000000000),(20258490850937139/125000000000000000)⟩ ⟨(4833/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_22 := job63.block.steps[22]'(by decide +kernel)
theorem s63_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_22 :=
  LocalHeight.absolute pe context job63 s63_22 b063_5 (4833/41600) (500240318204760893/500000000000000000) ⟨(23235576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(1971489232635729457/250000000000000000),(17983064531282413/100000000000000000)⟩ ⟨(4833/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_23 := job63.block.steps[23]'(by decide +kernel)
theorem s63_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_23 :=
  LocalHeight.absolute pe context job63 s63_23 b063_5 (4833/41600) (500240318204760893/500000000000000000) ⟨(23235576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(1971489232635729457/250000000000000000),(23678654941631707/125000000000000000)⟩ ⟨(4833/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_24 := job63.block.steps[24]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_6 : PairBlock :=
  ⟨.square (4807/41600) (23110576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1179/1600), (1181/1600), (1000000000000000001/1000000000000000000), (21/50), (5393/100000), (5684948389279323/250000000000000000), (109105017203573559/1000000000000000000), 1, 769, (76625097149760087/250000000000000000), 20, [((1179/3200), (-346573590279972143/500000000000000000))]⟩,
   (4807/41600), 700, (0)⟩

theorem b063_6_check : b063_6.check r 240 = true := by decide +kernel

theorem b063_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23110576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4807/41600):ℚ)*ℓ)) (Real.exp (((4807/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4807/41600) (3081/25) (6633/5000) (8678448591350783846650574057/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4807/41600) (3081/25) (6633/5000) (8678448591350783846650574057/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_24 :=
  LocalHeight.absolute pe context job63 s63_24 b063_6 (4807/41600) (500240318204760893/500000000000000000) ⟨(23110576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(7925017145469785897/1000000000000000000),(29501731439841373/200000000000000000)⟩ ⟨(4807/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_25 := job63.block.steps[25]'(by decide +kernel)
theorem s63_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_25 :=
  LocalHeight.absolute pe context job63 s63_25 b063_6 (4807/41600) (500240318204760893/500000000000000000) ⟨(23110576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(7925017145469785897/1000000000000000000),(5114864785382083/31250000000000000)⟩ ⟨(4807/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_26 := job63.block.steps[26]'(by decide +kernel)
theorem s63_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_26 :=
  LocalHeight.absolute pe context job63 s63_26 b063_6 (4807/41600) (500240318204760893/500000000000000000) ⟨(23110576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(7925017145469785897/1000000000000000000),(22701825170766611/125000000000000000)⟩ ⟨(4807/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_27 := job63.block.steps[27]'(by decide +kernel)
theorem s63_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_27 :=
  LocalHeight.absolute pe context job63 s63_27 b063_6 (4807/41600) (500240318204760893/500000000000000000) ⟨(23110576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(7925017145469785897/1000000000000000000),(191308415565318981/1000000000000000000)⟩ ⟨(4807/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_28 := job63.block.steps[28]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_7 : PairBlock :=
  ⟨.square (4781/41600) (22985576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1181/1600), (1183/1600), (1000000000000000001/1000000000000000000), (21/50), (53617/1000000), (1449144654479679/250000000000000000), (110516951781840107/1000000000000000000), 1, 740, (15638856985007631/50000000000000000), 20, [((1181/3200), (-346573590279972143/500000000000000000))]⟩,
   (4781/41600), 700, (0)⟩

theorem b063_7_check : b063_7.check r 240 = true := by decide +kernel

theorem b063_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22985576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4781/41600):ℚ)*ℓ)) (Real.exp (((4781/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4781/41600) (3081/25) (6633/5000) (8904152838550922319884074469/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4781/41600) (3081/25) (6633/5000) (8904152838550922319884074469/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_28 :=
  LocalHeight.absolute pe context job63 s63_28 b063_7 (4781/41600) (500240318204760893/500000000000000000) ⟨(22985576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(199111655689998469/25000000000000000),(14897926697790119/100000000000000000)⟩ ⟨(4781/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_29 := job63.block.steps[29]'(by decide +kernel)
theorem s63_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_29 :=
  LocalHeight.absolute pe context job63 s63_29 b063_7 (4781/41600) (500240318204760893/500000000000000000) ⟨(22985576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(199111655689998469/25000000000000000),(2582929100182331/15625000000000000)⟩ ⟨(4781/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_30 := job63.block.steps[30]'(by decide +kernel)
theorem s63_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_30 :=
  LocalHeight.absolute pe context job63 s63_30 b063_7 (4781/41600) (500240318204760893/500000000000000000) ⟨(22985576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(199111655689998469/25000000000000000),(183425235492928687/1000000000000000000)⟩ ⟨(4781/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_31 := job63.block.steps[31]'(by decide +kernel)
theorem s63_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_31 :=
  LocalHeight.absolute pe context job63 s63_31 b063_7 (4781/41600) (500240318204760893/500000000000000000) ⟨(22985576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(199111655689998469/25000000000000000),(1509497606508223/7812500000000000)⟩ ⟨(4781/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_32 := job63.block.steps[32]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_8 : PairBlock :=
  ⟨.square (951/8320) (22860576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1183/1600), (237/320), (1000000000000000001/1000000000000000000), (21/50), (10661/200000), (-35345984829429/3125000000000000), (1399281994943143/12500000000000000), 1, 712, (4990252945902901/15625000000000000), 20, [((1183/3200), (-346573590279972143/500000000000000000))]⟩,
   (951/8320), 700, (0)⟩

theorem b063_8_check : b063_8.check r 240 = true := by decide +kernel

theorem b063_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22860576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((951/8320):ℚ)*ℓ)) (Real.exp (((951/8320):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (951/8320) (3081/25) (6633/5000) (9135727075838338841796330359/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (951/8320) (3081/25) (6633/5000) (9135727075838338841796330359/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_32 :=
  LocalHeight.absolute pe context job63 s63_32 b063_8 (951/8320) (500240318204760893/500000000000000000) ⟨(22860576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(2001077503270992079/250000000000000000),(37617994771357869/250000000000000000)⟩ ⟨(951/8320),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_33 := job63.block.steps[33]'(by decide +kernel)
theorem s63_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_33 :=
  LocalHeight.absolute pe context job63 s63_33 b063_8 (951/8320) (500240318204760893/500000000000000000) ⟨(22860576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(2001077503270992079/250000000000000000),(166963776445242787/1000000000000000000)⟩ ⟨(951/8320),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_34 := job63.block.steps[34]'(by decide +kernel)
theorem s63_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_34 :=
  LocalHeight.absolute pe context job63 s63_34 b063_8 (951/8320) (500240318204760893/500000000000000000) ⟨(22860576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(2001077503270992079/250000000000000000),(185263082298065021/1000000000000000000)⟩ ⟨(951/8320),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_35 := job63.block.steps[35]'(by decide +kernel)
theorem s63_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_35 :=
  LocalHeight.absolute pe context job63 s63_35 b063_8 (951/8320) (500240318204760893/500000000000000000) ⟨(22860576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(2001077503270992079/250000000000000000),(48787909219009711/250000000000000000)⟩ ⟨(951/8320),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_36 := job63.block.steps[36]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_9 : PairBlock :=
  ⟨.square (4729/41600) (22735576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(237/320), (1187/1600), (1000000000000000001/1000000000000000000), (21/50), (828/15625), (-3586822470264813/125000000000000000), (56695607490088271/500000000000000000), 1, 685, (163154342354667983/500000000000000000), 20, [((237/640), (-346573590279972143/500000000000000000))]⟩,
   (4729/41600), 700, (0)⟩

theorem b063_9_check : b063_9.check r 240 = true := by decide +kernel

theorem b063_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22735576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4729/41600):ℚ)*ℓ)) (Real.exp (((4729/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4729/41600) (3081/25) (6633/5000) (9373323966638964377143508713/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4729/41600) (3081/25) (6633/5000) (9373323966638964377143508713/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_36 :=
  LocalHeight.absolute pe context job63 s63_36 b063_9 (4729/41600) (500240318204760893/500000000000000000) ⟨(22735576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(402227722772277229/50000000000000000),(37996809665708669/250000000000000000)⟩ ⟨(4729/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_37 := job63.block.steps[37]'(by decide +kernel)
theorem s63_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_37 :=
  LocalHeight.absolute pe context job63 s63_37 b063_9 (4729/41600) (500240318204760893/500000000000000000) ⟨(22735576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(402227722772277229/50000000000000000),(42161277290411143/250000000000000000)⟩ ⟨(4729/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_38 := job63.block.steps[38]'(by decide +kernel)
theorem s63_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_38 :=
  LocalHeight.absolute pe context job63 s63_38 b063_9 (4729/41600) (500240318204760893/500000000000000000) ⟨(22735576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(402227722772277229/50000000000000000),(187128689845048893/1000000000000000000)⟩ ⟨(4729/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_39 := job63.block.steps[39]'(by decide +kernel)
theorem s63_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_39 :=
  LocalHeight.absolute pe context job63 s63_39 b063_9 (4729/41600) (500240318204760893/500000000000000000) ⟨(22735576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(402227722772277229/50000000000000000),(98558411305540759/500000000000000000)⟩ ⟨(4729/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_40 := job63.block.steps[40]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_10 : PairBlock :=
  ⟨.square (4703/41600) (22610576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1187/1600), (1189/1600), (1000000000000000001/1000000000000000000), (21/50), (1317/25000), (-2312339523671841/50000000000000000), (22970779841223947/200000000000000000), 1, 660, (166646363569235817/500000000000000000), 20, [((1187/3200), (-346573590279972143/500000000000000000))]⟩,
   (4703/41600), 700, (0)⟩

theorem b063_10_check : b063_10.check r 240 = true := by decide +kernel

theorem b063_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22610576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4703/41600):ℚ)*ℓ)) (Real.exp (((4703/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4703/41600) (3081/25) (6633/5000) (4808550072381952194363635551/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4703/41600) (3081/25) (6633/5000) (4808550072381952194363635551/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_40 :=
  LocalHeight.absolute pe context job63 s63_40 b063_10 (4703/41600) (500240318204760893/500000000000000000) ⟨(22610576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(8085205628546995283/1000000000000000000),(19190687764282827/125000000000000000)⟩ ⟨(4703/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_41 := job63.block.steps[41]'(by decide +kernel)
theorem s63_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_41 :=
  LocalHeight.absolute pe context job63 s63_41 b063_10 (4703/41600) (500240318204760893/500000000000000000) ⟨(22610576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(8085205628546995283/1000000000000000000),(42587991746782257/250000000000000000)⟩ ⟨(4703/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_42 := job63.block.steps[42]'(by decide +kernel)
theorem s63_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_42 :=
  LocalHeight.absolute pe context job63 s63_42 b063_10 (4703/41600) (500240318204760893/500000000000000000) ⟨(22610576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(8085205628546995283/1000000000000000000),(47255655016170667/250000000000000000)⟩ ⟨(4703/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_43 := job63.block.steps[43]'(by decide +kernel)
theorem s63_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_43 :=
  LocalHeight.absolute pe context job63 s63_43 b063_10 (4703/41600) (500240318204760893/500000000000000000) ⟨(22610576923076923/200000000000000000),(6633/5000),(74298178590042781/200000000000000000),(8085205628546995283/1000000000000000000),(99555921381228373/500000000000000000)⟩ ⟨(4703/41600),0,(652924118355779433/500000000000000000),(1000000),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_44 := job63.block.steps[44]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_11 : PairBlock :=
  ⟨.square (4677/41600) (22485576923076923/200000000000000000) (6633/5000) (500240318204760893/500000000000000000),
   ⟨(1189/1600), (1191/1600), (1000000000000000001/1000000000000000000), (21/50), (52367/1000000), (-8010345617313783/125000000000000000), (58170115205771261/500000000000000000), 1, 635, (34089321845042139/100000000000000000), 20, [((1189/3200), (-346573590279972143/500000000000000000))]⟩,
   (4677/41600), 700, (0)⟩

theorem b063_11_check : b063_11.check r 240 = true := by decide +kernel

theorem b063_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22485576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4677/41600):ℚ)*ℓ)) (Real.exp (((4677/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4677/41600) (3081/25) (6633/5000) (9867216317669000436662766207/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4677/41600) (3081/25) (6633/5000) (9867216317669000436662766207/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_44 :=
  LocalHeight.absolute pe context job63 s63_44 b063_11 (4677/41600) (500240318204760893/500000000000000000) ⟨(22485576923076923/200000000000000000),(6633/5000),(57287728424169063/200000000000000000),(8126269729645257097/1000000000000000000),(155087237450700579/1000000000000000000)⟩ ⟨(4677/41600),0,(286664842533022863/250000000000000000),(1000000),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_45 := job63.block.steps[45]'(by decide +kernel)
theorem s63_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_45 :=
  LocalHeight.absolute pe context job63 s63_45 b063_11 (4677/41600) (500240318204760893/500000000000000000) ⟨(22485576923076923/200000000000000000),(6633/5000),(39729055950336463/125000000000000000),(8126269729645257097/1000000000000000000),(43021217306724583/250000000000000000)⟩ ⟨(4677/41600),0,(1207863165422798987/1000000000000000000),(1000000),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_46 := job63.block.steps[46]'(by decide +kernel)
theorem s63_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_46 :=
  LocalHeight.absolute pe context job63 s63_46 b063_11 (4677/41600) (500240318204760893/500000000000000000) ⟨(22485576923076923/200000000000000000),(6633/5000),(70533405689375953/200000000000000000),(8126269729645257097/1000000000000000000),(4773636229456373/25000000000000000)⟩ ⟨(4677/41600),0,(318083439682946003/250000000000000000),(1000000),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_47 := job63.block.steps[47]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_12 : PairBlock :=
  ⟨.square (103040094833333333333333518937/962490880000000000000001664000) (107055658369805367/1000000000000000000) (53/40) (500240318204760893/500000000000000000),
   ⟨(364743853469/500000000000), (375636649323/500000000000), (1000000000000000001/1000000000000000000), (21/50), (12901/250000), (-542673252787329/5000000000000000), (2400891084262443/20000000000000000), 1, 578, (361005001072594009/1000000000000000000), 20, [((364743853469/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (103040094833333333333333518937/962490880000000000000001664000), 700, (0)⟩

theorem b063_12_check : b063_12.check r 240 = true := by decide +kernel

theorem b063_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((107055658369805367/1000000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((103040094833333333333333518937/962490880000000000000001664000):ℚ)*ℓ)) (Real.exp (((103040094833333333333333518937/962490880000000000000001664000):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (103040094833333333333333518937/962490880000000000000001664000) (3081/25) (53/40) (12303808309937890058057626879/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (103040094833333333333333518937/962490880000000000000001664000) (3081/25) (53/40) (12303808309937890058057626879/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_47 :=
  LocalHeight.absolute pe context job63 s63_47 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(2568090141265483/100000000000000000),(1699630352206374861/200000000000000000),(7602369992737199/500000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(171625468324715551/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_48 := job63.block.steps[48]'(by decide +kernel)
theorem s63_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_48 :=
  LocalHeight.absolute pe context job63 s63_48 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(13517030371151199/500000000000000000),(1699630352206374861/200000000000000000),(4001474264214077/250000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(35217801542874363/100000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_49 := job63.block.steps[49]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_13 : PairBlock :=
  ⟨.square (4651/41600) (22360576923076923/200000000000000000) (53/40) (500240318204760893/500000000000000000),
   ⟨(1191/1600), (1193/1600), (1000000000000000001/1000000000000000000), (21/50), (10411/200000), (-2565358242170919/31250000000000000), (14730119414056973/125000000000000000), 1, 611, (348847812832313903/1000000000000000000), 20, [((1191/3200), (-346573590279972143/500000000000000000))]⟩,
   (4651/41600), 700, (0)⟩

theorem b063_13_check : b063_13.check r 240 = true := by decide +kernel

theorem b063_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22360576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((4651/41600):ℚ)*ℓ)) (Real.exp (((4651/41600):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (4651/41600) (3081/25) (53/40) (2530959343099977205683277737/250000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (4651/41600) (3081/25) (53/40) (2530959343099977205683277737/250000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_49 :=
  LocalHeight.absolute pe context job63 s63_49 b063_13 (4651/41600) (500240318204760893/500000000000000000) ⟨(22360576923076923/200000000000000000),(53/40),(79459899624244309/250000000000000000),(20421521141510669/2500000000000000),(86942547494825887/500000000000000000)⟩ ⟨(4651/41600),0,(1207863165422798987/1000000000000000000),(963750),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_50 := job63.block.steps[50]'(by decide +kernel)
theorem s63_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_50 :=
  LocalHeight.absolute pe context job63 s63_50 b063_13 (4651/41600) (500240318204760893/500000000000000000) ⟨(22360576923076923/200000000000000000),(53/40),(88168740770608011/250000000000000000),(20421521141510669/2500000000000000),(19294298050355689/100000000000000000)⟩ ⟨(4651/41600),0,(318083439682946003/250000000000000000),(963750),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_51 := job63.block.steps[51]'(by decide +kernel)
theorem s63_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_51 :=
  LocalHeight.absolute pe context job63 s63_51 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(17473761263258873/500000000000000000),(1699630352206374861/200000000000000000),(20691173748689691/1000000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(40041910993470603/100000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_52 := job63.block.steps[52]'(by decide +kernel)
theorem s63_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_52 :=
  LocalHeight.absolute pe context job63 s63_52 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(36788951898289061/1000000000000000000),(1699630352206374861/200000000000000000),(10890708993492919/500000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(410832986657146283/1000000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_53 := job63.block.steps[53]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_14 : PairBlock :=
  ⟨.square (185/1664) (22235576923076923/200000000000000000) (53/40) (500240318204760893/500000000000000000),
   ⟨(1193/1600), (239/320), (1000000000000000001/1000000000000000000), (21/50), (25871/500000), (-25097826570878067/250000000000000000), (119365942190292689/1000000000000000000), 1, 587, (35753658750475077/100000000000000000), 20, [((1193/3200), (-346573590279972143/500000000000000000))]⟩,
   (185/1664), 700, (0)⟩

theorem b063_14_check : b063_14.check r 240 = true := by decide +kernel

theorem b063_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22235576923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((185/1664):ℚ)*ℓ)) (Real.exp (((185/1664):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (3081/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (185/1664) (3081/25) (53/40) (8114947253353546647072189/781250000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (185/1664) (3081/25) (53/40) (8114947253353546647072189/781250000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_53 :=
  LocalHeight.absolute pe context job63 s63_53 b063_14 (185/1664) (500240318204760893/500000000000000000) ⟨(22235576923076923/200000000000000000),(53/40),(317855393602787351/1000000000000000000),(8210526315789473711/1000000000000000000),(17568103706922379/100000000000000000)⟩ ⟨(185/1664),0,(1207863165422798987/1000000000000000000),(892304),(2)⟩
    b063_14_check rfl (b063_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_54 := job63.block.steps[54]'(by decide +kernel)
theorem s63_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_54 :=
  LocalHeight.absolute pe context job63 s63_54 b063_14 (185/1664) (500240318204760893/500000000000000000) ⟨(22235576923076923/200000000000000000),(53/40),(88173122334756097/250000000000000000),(8210526315789473711/1000000000000000000),(194935758652052037/1000000000000000000)⟩ ⟨(185/1664),0,(318083439682946003/250000000000000000),(892304),(2)⟩
    b063_14_check rfl (b063_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_55 := job63.block.steps[55]'(by decide +kernel)
theorem s63_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_55 :=
  LocalHeight.absolute pe context job63 s63_55 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(4755788401335587/100000000000000000),(1699630352206374861/200000000000000000),(28157316172947869/1000000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(116777149369191627/250000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_56 := job63.block.steps[56]'(by decide +kernel)
theorem s63_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_56 :=
  LocalHeight.absolute pe context job63 s63_56 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(50063769356588327/1000000000000000000),(1699630352206374861/200000000000000000),(14820480471619759/500000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(239628448584663347/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_57 := job63.block.steps[57]'(by decide +kernel)
theorem s63_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_57 :=
  LocalHeight.absolute pe context job63 s63_57 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(27745612167838223/500000000000000000),(1699630352206374861/200000000000000000),(6570872446742257/200000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(252283447472697099/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_58 := job63.block.steps[58]'(by decide +kernel)
theorem s63_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_58 :=
  LocalHeight.absolute pe context job63 s63_58 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(61573087766689229/1000000000000000000),(1699630352206374861/200000000000000000),(2278450955030461/62500000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(265749263805383763/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_59 := job63.block.steps[59]'(by decide +kernel)
theorem s63_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_59 :=
  LocalHeight.absolute pe context job63 s63_59 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(64859597045076843/1000000000000000000),(1699630352206374861/200000000000000000),(768020789291359/20000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(109099740588054621/200000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_60 := job63.block.steps[60]'(by decide +kernel)
theorem s63_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_60 :=
  LocalHeight.absolute pe context job63 s63_60 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(68321526196475459/1000000000000000000),(1699630352206374861/200000000000000000),(2528170216204643/62500000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(111973531233350469/200000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_61 := job63.block.steps[61]'(by decide +kernel)
theorem s63_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_61 :=
  LocalHeight.absolute pe context job63 s63_61 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(37904798274068029/500000000000000000),(1699630352206374861/200000000000000000),(5610517644009397/125000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(589751008023869953/1000000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_62 := job63.block.steps[62]'(by decide +kernel)
theorem s63_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_62 :=
  LocalHeight.absolute pe context job63 s63_62 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(42059181408389273/500000000000000000),(1699630352206374861/200000000000000000),(9960692688167567/200000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(77653675746893669/125000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_63 := job63.block.steps[63]'(by decide +kernel)
theorem s63_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_63 :=
  LocalHeight.absolute pe context job63 s63_63 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(44304121445566357/500000000000000000),(1699630352206374861/200000000000000000),(5246176028172977/100000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(318796588874063907/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_64 := job63.block.steps[64]'(by decide +kernel)
theorem s63_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_64 :=
  LocalHeight.absolute pe context job63 s63_64 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(46668886824125749/500000000000000000),(1699630352206374861/200000000000000000),(11052389138065049/200000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(163596996697552367/250000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_65 := job63.block.steps[65]'(by decide +kernel)
theorem s63_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_65 :=
  LocalHeight.absolute pe context job63 s63_65 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(51783818050453767/500000000000000000),(1699630352206374861/200000000000000000),(15329670019376277/250000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(68931643147696283/100000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_66 := job63.block.steps[66]'(by decide +kernel)
theorem s63_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_66 :=
  LocalHeight.absolute pe context job63 s63_66 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(28729674033024627/250000000000000000),(1699630352206374861/200000000000000000),(13607847061764547/200000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(726109207833708643/1000000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_67 := job63.block.steps[67]'(by decide +kernel)
theorem s63_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_67 :=
  LocalHeight.absolute pe context job63 s63_67 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(24210513373363401/200000000000000000),(1699630352206374861/200000000000000000),(71670880013472693/1000000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(372617806531674117/500000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_68 := job63.block.steps[68]'(by decide +kernel)
theorem s63_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_68 :=
  LocalHeight.absolute pe context job63 s63_68 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(1275138375064821/10000000000000000),(1699630352206374861/200000000000000000),(75496366450778073/1000000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(152973165189524787/200000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_69 := job63.block.steps[69]'(by decide +kernel)
theorem s63_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_69 :=
  LocalHeight.absolute pe context job63 s63_69 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(14148941210522421/100000000000000000),(1699630352206374861/200000000000000000),(83770802558256873/1000000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(805691107330676379/1000000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_70 := job63.block.steps[70]'(by decide +kernel)
theorem s63_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_70 :=
  LocalHeight.absolute pe context job63 s63_70 b063_12 (103040094833333333333333518937/962490880000000000000001664000) (500240318204760893/500000000000000000) ⟨(107055658369805367/1000000000000000000),(53/40),(35578654624941231/250000000000000000),(1699630352206374861/200000000000000000),(21064844411522701/250000000000000000)⟩ ⟨(103040094833333333333333518937/962490880000000000000001664000),0,(8080372010964467/10000000000000000),(536885),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid63 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job63.block.steps, PrimeHeightJob r job63 s := by
  intro s hs
  change s∈[s63_0,s63_1,s63_2,s63_3,s63_4,s63_5,s63_6,s63_7,s63_8,s63_9,s63_10,s63_11,s63_12,s63_13,s63_14,s63_15,s63_16,s63_17,s63_18,s63_19,s63_20,s63_21,s63_22,s63_23,s63_24,s63_25,s63_26,s63_27,s63_28,s63_29,s63_30,s63_31,s63_32,s63_33,s63_34,s63_35,s63_36,s63_37,s63_38,s63_39,s63_40,s63_41,s63_42,s63_43,s63_44,s63_45,s63_46,s63_47,s63_48,s63_49,s63_50,s63_51,s63_52,s63_53,s63_54,s63_55,s63_56,s63_57,s63_58,s63_59,s63_60,s63_61,s63_62,s63_63,s63_64,s63_65,s63_66,s63_67,s63_68,s63_69,s63_70] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s63_0_paid pe
  · exact s63_1_paid pe
  · exact s63_2_paid pe
  · exact s63_3_paid pe
  · exact s63_4_paid pe
  · exact s63_5_paid pe
  · exact s63_6_paid pe
  · exact s63_7_paid pe
  · exact s63_8_paid pe
  · exact s63_9_paid pe
  · exact s63_10_paid pe
  · exact s63_11_paid pe
  · exact s63_12_paid pe
  · exact s63_13_paid pe
  · exact s63_14_paid pe
  · exact s63_15_paid pe
  · exact s63_16_paid pe
  · exact s63_17_paid pe
  · exact s63_18_paid pe
  · exact s63_19_paid pe
  · exact s63_20_paid pe
  · exact s63_21_paid pe
  · exact s63_22_paid pe
  · exact s63_23_paid pe
  · exact s63_24_paid pe
  · exact s63_25_paid pe
  · exact s63_26_paid pe
  · exact s63_27_paid pe
  · exact s63_28_paid pe
  · exact s63_29_paid pe
  · exact s63_30_paid pe
  · exact s63_31_paid pe
  · exact s63_32_paid pe
  · exact s63_33_paid pe
  · exact s63_34_paid pe
  · exact s63_35_paid pe
  · exact s63_36_paid pe
  · exact s63_37_paid pe
  · exact s63_38_paid pe
  · exact s63_39_paid pe
  · exact s63_40_paid pe
  · exact s63_41_paid pe
  · exact s63_42_paid pe
  · exact s63_43_paid pe
  · exact s63_44_paid pe
  · exact s63_45_paid pe
  · exact s63_46_paid pe
  · exact s63_47_paid pe
  · exact s63_48_paid pe
  · exact s63_49_paid pe
  · exact s63_50_paid pe
  · exact s63_51_paid pe
  · exact s63_52_paid pe
  · exact s63_53_paid pe
  · exact s63_54_paid pe
  · exact s63_55_paid pe
  · exact s63_56_paid pe
  · exact s63_57_paid pe
  · exact s63_58_paid pe
  · exact s63_59_paid pe
  · exact s63_60_paid pe
  · exact s63_61_paid pe
  · exact s63_62_paid pe
  · exact s63_63_paid pe
  · exact s63_64_paid pe
  · exact s63_65_paid pe
  · exact s63_66_paid pe
  · exact s63_67_paid pe
  · exact s63_68_paid pe
  · exact s63_69_paid pe
  · exact s63_70_paid pe
#print axioms paid63
def s69_0 := job69.block.steps[0]'(by decide +kernel)
theorem s69_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_0 :=
  S8FlexTree.price_substep r job69 _ s69_0 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K0End3D2.paid pe)
def s69_1 := job69.block.steps[1]'(by decide +kernel)
theorem s69_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_1 :=
  S8FlexTree.price_substep r job69 _ s69_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K0End3D2.paid pe)
def s69_2 := job69.block.steps[2]'(by decide +kernel)
theorem s69_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_2 :=
  S8FlexTree.price_substep r job69 _ s69_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K0End3D2.paid pe)
def s69_3 := job69.block.steps[3]'(by decide +kernel)
theorem s69_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_3 :=
  S8FlexTree.price_substep r job69 _ s69_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K0End3D2.paid pe)
def s69_4 := job69.block.steps[4]'(by decide +kernel)
theorem s69_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_4 :=
  S8FlexTree.price_substep r job69 _ s69_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K4End7D2.paid pe)
def s69_5 := job69.block.steps[5]'(by decide +kernel)
theorem s69_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_5 :=
  S8FlexTree.price_substep r job69 _ s69_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K4End7D2.paid pe)
def s69_6 := job69.block.steps[6]'(by decide +kernel)
theorem s69_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_6 :=
  S8FlexTree.price_substep r job69 _ s69_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K4End7D2.paid pe)
def s69_7 := job69.block.steps[7]'(by decide +kernel)
theorem s69_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_7 :=
  S8FlexTree.price_substep r job69 _ s69_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K4End7D2.paid pe)
def s69_8 := job69.block.steps[8]'(by decide +kernel)
theorem s69_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_8 :=
  S8FlexTree.price_substep r job69 _ s69_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K8End11D2.paid pe)
def s69_9 := job69.block.steps[9]'(by decide +kernel)
theorem s69_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_9 :=
  S8FlexTree.price_substep r job69 _ s69_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K8End11D2.paid pe)
def s69_10 := job69.block.steps[10]'(by decide +kernel)
theorem s69_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_10 :=
  S8FlexTree.price_substep r job69 _ s69_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K8End11D2.paid pe)
def s69_11 := job69.block.steps[11]'(by decide +kernel)
theorem s69_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_11 :=
  S8FlexTree.price_substep r job69 _ s69_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K8End11D2.paid pe)
def s69_12 := job69.block.steps[12]'(by decide +kernel)
theorem s69_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_12 :=
  S8FlexTree.price_substep r job69 _ s69_12 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K12End15D2.paid pe)
def s69_13 := job69.block.steps[13]'(by decide +kernel)
theorem s69_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_13 :=
  S8FlexTree.price_substep r job69 _ s69_13 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K12End15D2.paid pe)
def s69_14 := job69.block.steps[14]'(by decide +kernel)
theorem s69_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_14 :=
  S8FlexTree.price_substep r job69 _ s69_14 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K12End15D2.paid pe)
def s69_15 := job69.block.steps[15]'(by decide +kernel)
theorem s69_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_15 :=
  S8FlexTree.price_substep r job69 _ s69_15 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K12End15D2.paid pe)
def s69_16 := job69.block.steps[16]'(by decide +kernel)
theorem s69_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_16 :=
  S8FlexTree.price_substep r job69 _ s69_16 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K16End19D2.paid pe)
def s69_17 := job69.block.steps[17]'(by decide +kernel)
theorem s69_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_17 :=
  S8FlexTree.price_substep r job69 _ s69_17 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K16End19D2.paid pe)
def s69_18 := job69.block.steps[18]'(by decide +kernel)
theorem s69_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_18 :=
  S8FlexTree.price_substep r job69 _ s69_18 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K16End19D2.paid pe)
def s69_19 := job69.block.steps[19]'(by decide +kernel)
theorem s69_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_19 :=
  S8FlexTree.price_substep r job69 _ s69_19 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K16End19D2.paid pe)
def s69_20 := job69.block.steps[20]'(by decide +kernel)
theorem s69_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_20 :=
  S8FlexTree.price_substep r job69 _ s69_20 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K20End23D2.paid pe)
def s69_21 := job69.block.steps[21]'(by decide +kernel)
theorem s69_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_21 :=
  S8FlexTree.price_substep r job69 _ s69_21 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K20End23D2.paid pe)
def s69_22 := job69.block.steps[22]'(by decide +kernel)
theorem s69_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_22 :=
  S8FlexTree.price_substep r job69 _ s69_22 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K20End23D2.paid pe)
def s69_23 := job69.block.steps[23]'(by decide +kernel)
theorem s69_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_23 :=
  S8FlexTree.price_substep r job69 _ s69_23 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K20End23D2.paid pe)
def s69_24 := job69.block.steps[24]'(by decide +kernel)
theorem s69_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_24 :=
  S8FlexTree.price_substep r job69 _ s69_24 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K24End27D2.paid pe)
def s69_25 := job69.block.steps[25]'(by decide +kernel)
theorem s69_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_25 :=
  S8FlexTree.price_substep r job69 _ s69_25 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K24End27D2.paid pe)
def s69_26 := job69.block.steps[26]'(by decide +kernel)
theorem s69_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_26 :=
  S8FlexTree.price_substep r job69 _ s69_26 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K24End27D2.paid pe)
def s69_27 := job69.block.steps[27]'(by decide +kernel)
theorem s69_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_27 :=
  S8FlexTree.price_substep r job69 _ s69_27 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K24End27D2.paid pe)
def s69_28 := job69.block.steps[28]'(by decide +kernel)
theorem s69_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_28 :=
  S8FlexTree.price_substep r job69 _ s69_28 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K28End31D2.paid pe)
def s69_29 := job69.block.steps[29]'(by decide +kernel)
theorem s69_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_29 :=
  S8FlexTree.price_substep r job69 _ s69_29 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K28End31D2.paid pe)
def s69_30 := job69.block.steps[30]'(by decide +kernel)
theorem s69_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_30 :=
  S8FlexTree.price_substep r job69 _ s69_30 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K28End31D2.paid pe)
def s69_31 := job69.block.steps[31]'(by decide +kernel)
theorem s69_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_31 :=
  S8FlexTree.price_substep r job69 _ s69_31 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K28End31D2.paid pe)
def s69_32 := job69.block.steps[32]'(by decide +kernel)
theorem s69_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_32 :=
  S8FlexTree.price_substep r job69 _ s69_32 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K32End35D2.paid pe)
def s69_33 := job69.block.steps[33]'(by decide +kernel)
theorem s69_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_33 :=
  S8FlexTree.price_substep r job69 _ s69_33 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K32End35D2.paid pe)
def s69_34 := job69.block.steps[34]'(by decide +kernel)
theorem s69_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_34 :=
  S8FlexTree.price_substep r job69 _ s69_34 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K32End35D2.paid pe)
def s69_35 := job69.block.steps[35]'(by decide +kernel)
theorem s69_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_35 :=
  S8FlexTree.price_substep r job69 _ s69_35 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ69K32End35D2.paid pe)
theorem paid69 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job69.block.steps, PrimeHeightJob r job69 s := by
  intro s hs
  change s∈[s69_0,s69_1,s69_2,s69_3,s69_4,s69_5,s69_6,s69_7,s69_8,s69_9,s69_10,s69_11,s69_12,s69_13,s69_14,s69_15,s69_16,s69_17,s69_18,s69_19,s69_20,s69_21,s69_22,s69_23,s69_24,s69_25,s69_26,s69_27,s69_28,s69_29,s69_30,s69_31,s69_32,s69_33,s69_34,s69_35] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s69_0_paid pe
  · exact s69_1_paid pe
  · exact s69_2_paid pe
  · exact s69_3_paid pe
  · exact s69_4_paid pe
  · exact s69_5_paid pe
  · exact s69_6_paid pe
  · exact s69_7_paid pe
  · exact s69_8_paid pe
  · exact s69_9_paid pe
  · exact s69_10_paid pe
  · exact s69_11_paid pe
  · exact s69_12_paid pe
  · exact s69_13_paid pe
  · exact s69_14_paid pe
  · exact s69_15_paid pe
  · exact s69_16_paid pe
  · exact s69_17_paid pe
  · exact s69_18_paid pe
  · exact s69_19_paid pe
  · exact s69_20_paid pe
  · exact s69_21_paid pe
  · exact s69_22_paid pe
  · exact s69_23_paid pe
  · exact s69_24_paid pe
  · exact s69_25_paid pe
  · exact s69_26_paid pe
  · exact s69_27_paid pe
  · exact s69_28_paid pe
  · exact s69_29_paid pe
  · exact s69_30_paid pe
  · exact s69_31_paid pe
  · exact s69_32_paid pe
  · exact s69_33_paid pe
  · exact s69_34_paid pe
  · exact s69_35_paid pe
#print axioms paid69
def s70_0 := job70.block.steps[0]'(by decide +kernel)
theorem s70_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_0 :=
  S8FlexTree.price_substep r job70 _ s70_0 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K0End3D2.paid pe)
def s70_1 := job70.block.steps[1]'(by decide +kernel)
theorem s70_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_1 :=
  S8FlexTree.price_substep r job70 _ s70_1 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K0End3D2.paid pe)
def s70_2 := job70.block.steps[2]'(by decide +kernel)
theorem s70_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_2 :=
  S8FlexTree.price_substep r job70 _ s70_2 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K0End3D2.paid pe)
def s70_3 := job70.block.steps[3]'(by decide +kernel)
theorem s70_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_3 :=
  S8FlexTree.price_substep r job70 _ s70_3 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K0End3D2.paid pe)
def s70_4 := job70.block.steps[4]'(by decide +kernel)
theorem s70_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_4 :=
  S8FlexTree.price_substep r job70 _ s70_4 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K4End7D2.paid pe)
def s70_5 := job70.block.steps[5]'(by decide +kernel)
theorem s70_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_5 :=
  S8FlexTree.price_substep r job70 _ s70_5 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K4End7D2.paid pe)
def s70_6 := job70.block.steps[6]'(by decide +kernel)
theorem s70_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_6 :=
  S8FlexTree.price_substep r job70 _ s70_6 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K4End7D2.paid pe)
def s70_7 := job70.block.steps[7]'(by decide +kernel)
theorem s70_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_7 :=
  S8FlexTree.price_substep r job70 _ s70_7 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K4End7D2.paid pe)
def s70_8 := job70.block.steps[8]'(by decide +kernel)
theorem s70_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_8 :=
  S8FlexTree.price_substep r job70 _ s70_8 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K8End11D2.paid pe)
def s70_9 := job70.block.steps[9]'(by decide +kernel)
theorem s70_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_9 :=
  S8FlexTree.price_substep r job70 _ s70_9 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K8End11D2.paid pe)
def s70_10 := job70.block.steps[10]'(by decide +kernel)
theorem s70_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_10 :=
  S8FlexTree.price_substep r job70 _ s70_10 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K8End11D2.paid pe)
def s70_11 := job70.block.steps[11]'(by decide +kernel)
theorem s70_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_11 :=
  S8FlexTree.price_substep r job70 _ s70_11 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K8End11D2.paid pe)
def s70_12 := job70.block.steps[12]'(by decide +kernel)
theorem s70_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_12 :=
  S8FlexTree.price_substep r job70 _ s70_12 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K12End15D2.paid pe)
def s70_13 := job70.block.steps[13]'(by decide +kernel)
theorem s70_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_13 :=
  S8FlexTree.price_substep r job70 _ s70_13 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K12End15D2.paid pe)
def s70_14 := job70.block.steps[14]'(by decide +kernel)
theorem s70_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_14 :=
  S8FlexTree.price_substep r job70 _ s70_14 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K12End15D2.paid pe)
def s70_15 := job70.block.steps[15]'(by decide +kernel)
theorem s70_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_15 :=
  S8FlexTree.price_substep r job70 _ s70_15 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K12End15D2.paid pe)
def s70_16 := job70.block.steps[16]'(by decide +kernel)
theorem s70_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_16 :=
  S8FlexTree.price_substep r job70 _ s70_16 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K16End19D2.paid pe)
def s70_17 := job70.block.steps[17]'(by decide +kernel)
theorem s70_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_17 :=
  S8FlexTree.price_substep r job70 _ s70_17 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K16End19D2.paid pe)
def s70_18 := job70.block.steps[18]'(by decide +kernel)
theorem s70_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_18 :=
  S8FlexTree.price_substep r job70 _ s70_18 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K16End19D2.paid pe)
def s70_19 := job70.block.steps[19]'(by decide +kernel)
theorem s70_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_19 :=
  S8FlexTree.price_substep r job70 _ s70_19 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K16End19D2.paid pe)
def s70_20 := job70.block.steps[20]'(by decide +kernel)
theorem s70_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_20 :=
  S8FlexTree.price_substep r job70 _ s70_20 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K20End23D2.paid pe)
def s70_21 := job70.block.steps[21]'(by decide +kernel)
theorem s70_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_21 :=
  S8FlexTree.price_substep r job70 _ s70_21 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K20End23D2.paid pe)
def s70_22 := job70.block.steps[22]'(by decide +kernel)
theorem s70_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_22 :=
  S8FlexTree.price_substep r job70 _ s70_22 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K20End23D2.paid pe)
def s70_23 := job70.block.steps[23]'(by decide +kernel)
theorem s70_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_23 :=
  S8FlexTree.price_substep r job70 _ s70_23 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K20End23D2.paid pe)
def s70_24 := job70.block.steps[24]'(by decide +kernel)
theorem s70_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_24 :=
  S8FlexTree.price_substep r job70 _ s70_24 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K24End27D2.paid pe)
def s70_25 := job70.block.steps[25]'(by decide +kernel)
theorem s70_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_25 :=
  S8FlexTree.price_substep r job70 _ s70_25 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K24End27D2.paid pe)
def s70_26 := job70.block.steps[26]'(by decide +kernel)
theorem s70_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_26 :=
  S8FlexTree.price_substep r job70 _ s70_26 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K24End27D2.paid pe)
def s70_27 := job70.block.steps[27]'(by decide +kernel)
theorem s70_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_27 :=
  S8FlexTree.price_substep r job70 _ s70_27 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K24End27D2.paid pe)
def s70_28 := job70.block.steps[28]'(by decide +kernel)
theorem s70_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_28 :=
  S8FlexTree.price_substep r job70 _ s70_28 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K28End31D2.paid pe)
def s70_29 := job70.block.steps[29]'(by decide +kernel)
theorem s70_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_29 :=
  S8FlexTree.price_substep r job70 _ s70_29 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K28End31D2.paid pe)
def s70_30 := job70.block.steps[30]'(by decide +kernel)
theorem s70_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_30 :=
  S8FlexTree.price_substep r job70 _ s70_30 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K28End31D2.paid pe)
def s70_31 := job70.block.steps[31]'(by decide +kernel)
theorem s70_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_31 :=
  S8FlexTree.price_substep r job70 _ s70_31 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K28End31D2.paid pe)
def s70_32 := job70.block.steps[32]'(by decide +kernel)
theorem s70_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_32 :=
  S8FlexTree.price_substep r job70 _ s70_32 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K32End35D2.paid pe)
def s70_33 := job70.block.steps[33]'(by decide +kernel)
theorem s70_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_33 :=
  S8FlexTree.price_substep r job70 _ s70_33 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K32End35D2.paid pe)
def s70_34 := job70.block.steps[34]'(by decide +kernel)
theorem s70_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_34 :=
  S8FlexTree.price_substep r job70 _ s70_34 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K32End35D2.paid pe)
def s70_35 := job70.block.steps[35]'(by decide +kernel)
theorem s70_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_35 :=
  S8FlexTree.price_substep r job70 _ s70_35 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K32End35D2.paid pe)
def s70_36 := job70.block.steps[36]'(by decide +kernel)
theorem s70_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_36 :=
  S8FlexTree.price_substep r job70 _ s70_36 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K36End39D2.paid pe)
def s70_37 := job70.block.steps[37]'(by decide +kernel)
theorem s70_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_37 :=
  S8FlexTree.price_substep r job70 _ s70_37 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K36End39D2.paid pe)
def s70_38 := job70.block.steps[38]'(by decide +kernel)
theorem s70_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_38 :=
  S8FlexTree.price_substep r job70 _ s70_38 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K36End39D2.paid pe)
def s70_39 := job70.block.steps[39]'(by decide +kernel)
theorem s70_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_39 :=
  S8FlexTree.price_substep r job70 _ s70_39 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K36End39D2.paid pe)
def s70_40 := job70.block.steps[40]'(by decide +kernel)
theorem s70_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_40 :=
  S8FlexTree.price_substep r job70 _ s70_40 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K40End43D2.paid pe)
def s70_41 := job70.block.steps[41]'(by decide +kernel)
theorem s70_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_41 :=
  S8FlexTree.price_substep r job70 _ s70_41 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K40End43D2.paid pe)
def s70_42 := job70.block.steps[42]'(by decide +kernel)
theorem s70_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_42 :=
  S8FlexTree.price_substep r job70 _ s70_42 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K40End43D2.paid pe)
def s70_43 := job70.block.steps[43]'(by decide +kernel)
theorem s70_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_43 :=
  S8FlexTree.price_substep r job70 _ s70_43 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K40End43D2.paid pe)
def s70_44 := job70.block.steps[44]'(by decide +kernel)
theorem s70_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_44 :=
  S8FlexTree.price_substep r job70 _ s70_44 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K44End47D2.paid pe)
def s70_45 := job70.block.steps[45]'(by decide +kernel)
theorem s70_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_45 :=
  S8FlexTree.price_substep r job70 _ s70_45 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K44End47D2.paid pe)
def s70_46 := job70.block.steps[46]'(by decide +kernel)
theorem s70_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_46 :=
  S8FlexTree.price_substep r job70 _ s70_46 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K44End47D2.paid pe)
def s70_47 := job70.block.steps[47]'(by decide +kernel)
theorem s70_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_47 :=
  S8FlexTree.price_substep r job70 _ s70_47 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K44End47D2.paid pe)
def s70_48 := job70.block.steps[48]'(by decide +kernel)
theorem s70_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_48 :=
  S8FlexTree.price_substep r job70 _ s70_48 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K48End51D2.paid pe)
def s70_49 := job70.block.steps[49]'(by decide +kernel)
theorem s70_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_49 :=
  S8FlexTree.price_substep r job70 _ s70_49 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K48End51D2.paid pe)
def s70_50 := job70.block.steps[50]'(by decide +kernel)
theorem s70_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_50 :=
  S8FlexTree.price_substep r job70 _ s70_50 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K48End51D2.paid pe)
def s70_51 := job70.block.steps[51]'(by decide +kernel)
theorem s70_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_51 :=
  S8FlexTree.price_substep r job70 _ s70_51 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K48End51D2.paid pe)
def s70_52 := job70.block.steps[52]'(by decide +kernel)
theorem s70_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_52 :=
  S8FlexTree.price_substep r job70 _ s70_52 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K52End55D2.paid pe)
def s70_53 := job70.block.steps[53]'(by decide +kernel)
theorem s70_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_53 :=
  S8FlexTree.price_substep r job70 _ s70_53 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K52End55D2.paid pe)
def s70_54 := job70.block.steps[54]'(by decide +kernel)
theorem s70_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_54 :=
  S8FlexTree.price_substep r job70 _ s70_54 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K52End55D2.paid pe)
def s70_55 := job70.block.steps[55]'(by decide +kernel)
theorem s70_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_55 :=
  S8FlexTree.price_substep r job70 _ s70_55 context.adm context.deg (by decide +kernel) (Dyadic237PriceJ70K52End55D2.paid pe)
def s70_56 := job70.block.steps[56]'(by decide +kernel)
theorem s70_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_56 :=
  S8FlexTree.price_substep r job70 _ s70_56 context.adm context.deg (by decide +kernel) (DyadicPure237J70K56End59PureD2.paid pe)
def s70_57 := job70.block.steps[57]'(by decide +kernel)
theorem s70_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_57 :=
  S8FlexTree.price_substep r job70 _ s70_57 context.adm context.deg (by decide +kernel) (DyadicPure237J70K56End59PureD2.paid pe)
def s70_58 := job70.block.steps[58]'(by decide +kernel)
theorem s70_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_58 :=
  S8FlexTree.price_substep r job70 _ s70_58 context.adm context.deg (by decide +kernel) (DyadicPure237J70K56End59PureD2.paid pe)
def s70_59 := job70.block.steps[59]'(by decide +kernel)
theorem s70_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_59 :=
  S8FlexTree.price_substep r job70 _ s70_59 context.adm context.deg (by decide +kernel) (DyadicPure237J70K56End59PureD2.paid pe)
def s70_60 := job70.block.steps[60]'(by decide +kernel)
theorem s70_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_60 :=
  S8FlexTree.price_substep r job70 _ s70_60 context.adm context.deg (by decide +kernel) (DyadicPure237J70K60End63PureD2.paid pe)
def s70_61 := job70.block.steps[61]'(by decide +kernel)
theorem s70_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_61 :=
  S8FlexTree.price_substep r job70 _ s70_61 context.adm context.deg (by decide +kernel) (DyadicPure237J70K60End63PureD2.paid pe)
def s70_62 := job70.block.steps[62]'(by decide +kernel)
theorem s70_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_62 :=
  S8FlexTree.price_substep r job70 _ s70_62 context.adm context.deg (by decide +kernel) (DyadicPure237J70K60End63PureD2.paid pe)
def s70_63 := job70.block.steps[63]'(by decide +kernel)
theorem s70_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_63 :=
  S8FlexTree.price_substep r job70 _ s70_63 context.adm context.deg (by decide +kernel) (DyadicPure237J70K60End63PureD2.paid pe)
def s70_64 := job70.block.steps[64]'(by decide +kernel)
theorem s70_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_64 :=
  S8FlexTree.price_substep r job70 _ s70_64 context.adm context.deg (by decide +kernel) (DyadicPure237J70K64End67PureD2.paid pe)
def s70_65 := job70.block.steps[65]'(by decide +kernel)
theorem s70_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_65 :=
  S8FlexTree.price_substep r job70 _ s70_65 context.adm context.deg (by decide +kernel) (DyadicPure237J70K64End67PureD2.paid pe)
def s70_66 := job70.block.steps[66]'(by decide +kernel)
theorem s70_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_66 :=
  S8FlexTree.price_substep r job70 _ s70_66 context.adm context.deg (by decide +kernel) (DyadicPure237J70K64End67PureD2.paid pe)
def s70_67 := job70.block.steps[67]'(by decide +kernel)
theorem s70_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_67 :=
  S8FlexTree.price_substep r job70 _ s70_67 context.adm context.deg (by decide +kernel) (DyadicPure237J70K64End67PureD2.paid pe)
def s70_68 := job70.block.steps[68]'(by decide +kernel)
theorem s70_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_68 :=
  S8FlexTree.price_substep r job70 _ s70_68 context.adm context.deg (by decide +kernel) (DyadicPure237J70K68End69PureD2.paid pe)
def s70_69 := job70.block.steps[69]'(by decide +kernel)
theorem s70_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_69 :=
  S8FlexTree.price_substep r job70 _ s70_69 context.adm context.deg (by decide +kernel) (DyadicPure237J70K68End69PureD2.paid pe)
theorem paid70 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job70.block.steps, PrimeHeightJob r job70 s := by
  intro s hs
  change s∈[s70_0,s70_1,s70_2,s70_3,s70_4,s70_5,s70_6,s70_7,s70_8,s70_9,s70_10,s70_11,s70_12,s70_13,s70_14,s70_15,s70_16,s70_17,s70_18,s70_19,s70_20,s70_21,s70_22,s70_23,s70_24,s70_25,s70_26,s70_27,s70_28,s70_29,s70_30,s70_31,s70_32,s70_33,s70_34,s70_35,s70_36,s70_37,s70_38,s70_39,s70_40,s70_41,s70_42,s70_43,s70_44,s70_45,s70_46,s70_47,s70_48,s70_49,s70_50,s70_51,s70_52,s70_53,s70_54,s70_55,s70_56,s70_57,s70_58,s70_59,s70_60,s70_61,s70_62,s70_63,s70_64,s70_65,s70_66,s70_67,s70_68,s70_69] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s70_0_paid pe
  · exact s70_1_paid pe
  · exact s70_2_paid pe
  · exact s70_3_paid pe
  · exact s70_4_paid pe
  · exact s70_5_paid pe
  · exact s70_6_paid pe
  · exact s70_7_paid pe
  · exact s70_8_paid pe
  · exact s70_9_paid pe
  · exact s70_10_paid pe
  · exact s70_11_paid pe
  · exact s70_12_paid pe
  · exact s70_13_paid pe
  · exact s70_14_paid pe
  · exact s70_15_paid pe
  · exact s70_16_paid pe
  · exact s70_17_paid pe
  · exact s70_18_paid pe
  · exact s70_19_paid pe
  · exact s70_20_paid pe
  · exact s70_21_paid pe
  · exact s70_22_paid pe
  · exact s70_23_paid pe
  · exact s70_24_paid pe
  · exact s70_25_paid pe
  · exact s70_26_paid pe
  · exact s70_27_paid pe
  · exact s70_28_paid pe
  · exact s70_29_paid pe
  · exact s70_30_paid pe
  · exact s70_31_paid pe
  · exact s70_32_paid pe
  · exact s70_33_paid pe
  · exact s70_34_paid pe
  · exact s70_35_paid pe
  · exact s70_36_paid pe
  · exact s70_37_paid pe
  · exact s70_38_paid pe
  · exact s70_39_paid pe
  · exact s70_40_paid pe
  · exact s70_41_paid pe
  · exact s70_42_paid pe
  · exact s70_43_paid pe
  · exact s70_44_paid pe
  · exact s70_45_paid pe
  · exact s70_46_paid pe
  · exact s70_47_paid pe
  · exact s70_48_paid pe
  · exact s70_49_paid pe
  · exact s70_50_paid pe
  · exact s70_51_paid pe
  · exact s70_52_paid pe
  · exact s70_53_paid pe
  · exact s70_54_paid pe
  · exact s70_55_paid pe
  · exact s70_56_paid pe
  · exact s70_57_paid pe
  · exact s70_58_paid pe
  · exact s70_59_paid pe
  · exact s70_60_paid pe
  · exact s70_61_paid pe
  · exact s70_62_paid pe
  · exact s70_63_paid pe
  · exact s70_64_paid pe
  · exact s70_65_paid pe
  · exact s70_66_paid pe
  · exact s70_67_paid pe
  · exact s70_68_paid pe
  · exact s70_69_paid pe
#print axioms paid70
def s71_0 := job71.block.steps[0]'(by decide +kernel)
theorem s71_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_0 :=
  S8FlexTree.price_substep r job71 _ s71_0 context.adm context.deg (by decide +kernel) (DyadicPure237J71K0End3PureD2.paid pe)
def s71_1 := job71.block.steps[1]'(by decide +kernel)
theorem s71_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_1 :=
  S8FlexTree.price_substep r job71 _ s71_1 context.adm context.deg (by decide +kernel) (DyadicPure237J71K0End3PureD2.paid pe)
def s71_2 := job71.block.steps[2]'(by decide +kernel)
theorem s71_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_2 :=
  S8FlexTree.price_substep r job71 _ s71_2 context.adm context.deg (by decide +kernel) (DyadicPure237J71K0End3PureD2.paid pe)
def s71_3 := job71.block.steps[3]'(by decide +kernel)
theorem s71_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_3 :=
  S8FlexTree.price_substep r job71 _ s71_3 context.adm context.deg (by decide +kernel) (DyadicPure237J71K0End3PureD2.paid pe)
def s71_4 := job71.block.steps[4]'(by decide +kernel)
theorem s71_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_4 :=
  S8FlexTree.price_substep r job71 _ s71_4 context.adm context.deg (by decide +kernel) (DyadicPure237J71K4End7PureD2.paid pe)
def s71_5 := job71.block.steps[5]'(by decide +kernel)
theorem s71_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_5 :=
  S8FlexTree.price_substep r job71 _ s71_5 context.adm context.deg (by decide +kernel) (DyadicPure237J71K4End7PureD2.paid pe)
def s71_6 := job71.block.steps[6]'(by decide +kernel)
theorem s71_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_6 :=
  S8FlexTree.price_substep r job71 _ s71_6 context.adm context.deg (by decide +kernel) (DyadicPure237J71K4End7PureD2.paid pe)
def s71_7 := job71.block.steps[7]'(by decide +kernel)
theorem s71_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_7 :=
  S8FlexTree.price_substep r job71 _ s71_7 context.adm context.deg (by decide +kernel) (DyadicPure237J71K4End7PureD2.paid pe)
def s71_8 := job71.block.steps[8]'(by decide +kernel)
theorem s71_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_8 :=
  S8FlexTree.price_substep r job71 _ s71_8 context.adm context.deg (by decide +kernel) (DyadicPure237J71K8End11PureD2.paid pe)
def s71_9 := job71.block.steps[9]'(by decide +kernel)
theorem s71_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_9 :=
  S8FlexTree.price_substep r job71 _ s71_9 context.adm context.deg (by decide +kernel) (DyadicPure237J71K8End11PureD2.paid pe)
def s71_10 := job71.block.steps[10]'(by decide +kernel)
theorem s71_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_10 :=
  S8FlexTree.price_substep r job71 _ s71_10 context.adm context.deg (by decide +kernel) (DyadicPure237J71K8End11PureD2.paid pe)
def s71_11 := job71.block.steps[11]'(by decide +kernel)
theorem s71_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_11 :=
  S8FlexTree.price_substep r job71 _ s71_11 context.adm context.deg (by decide +kernel) (DyadicPure237J71K8End11PureD2.paid pe)
def s71_12 := job71.block.steps[12]'(by decide +kernel)
theorem s71_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_12 :=
  S8FlexTree.price_substep r job71 _ s71_12 context.adm context.deg (by decide +kernel) (DyadicPure237J71K12End15PureD2.paid pe)
def s71_13 := job71.block.steps[13]'(by decide +kernel)
theorem s71_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_13 :=
  S8FlexTree.price_substep r job71 _ s71_13 context.adm context.deg (by decide +kernel) (DyadicPure237J71K12End15PureD2.paid pe)
def s71_14 := job71.block.steps[14]'(by decide +kernel)
theorem s71_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_14 :=
  S8FlexTree.price_substep r job71 _ s71_14 context.adm context.deg (by decide +kernel) (DyadicPure237J71K12End15PureD2.paid pe)
def s71_15 := job71.block.steps[15]'(by decide +kernel)
theorem s71_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_15 :=
  S8FlexTree.price_substep r job71 _ s71_15 context.adm context.deg (by decide +kernel) (DyadicPure237J71K12End15PureD2.paid pe)
def s71_16 := job71.block.steps[16]'(by decide +kernel)
theorem s71_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_16 :=
  S8FlexTree.price_substep r job71 _ s71_16 context.adm context.deg (by decide +kernel) (DyadicPure237J71K16End19PureD2.paid pe)
def s71_17 := job71.block.steps[17]'(by decide +kernel)
theorem s71_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_17 :=
  S8FlexTree.price_substep r job71 _ s71_17 context.adm context.deg (by decide +kernel) (DyadicPure237J71K16End19PureD2.paid pe)
def s71_18 := job71.block.steps[18]'(by decide +kernel)
theorem s71_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_18 :=
  S8FlexTree.price_substep r job71 _ s71_18 context.adm context.deg (by decide +kernel) (DyadicPure237J71K16End19PureD2.paid pe)
def s71_19 := job71.block.steps[19]'(by decide +kernel)
theorem s71_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_19 :=
  S8FlexTree.price_substep r job71 _ s71_19 context.adm context.deg (by decide +kernel) (DyadicPure237J71K16End19PureD2.paid pe)
def s71_20 := job71.block.steps[20]'(by decide +kernel)
theorem s71_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_20 :=
  S8FlexTree.price_substep r job71 _ s71_20 context.adm context.deg (by decide +kernel) (DyadicPure237J71K20End23PureD2.paid pe)
def s71_21 := job71.block.steps[21]'(by decide +kernel)
theorem s71_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_21 :=
  S8FlexTree.price_substep r job71 _ s71_21 context.adm context.deg (by decide +kernel) (DyadicPure237J71K20End23PureD2.paid pe)
def s71_22 := job71.block.steps[22]'(by decide +kernel)
theorem s71_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_22 :=
  S8FlexTree.price_substep r job71 _ s71_22 context.adm context.deg (by decide +kernel) (DyadicPure237J71K20End23PureD2.paid pe)
def s71_23 := job71.block.steps[23]'(by decide +kernel)
theorem s71_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_23 :=
  S8FlexTree.price_substep r job71 _ s71_23 context.adm context.deg (by decide +kernel) (DyadicPure237J71K20End23PureD2.paid pe)
def s71_24 := job71.block.steps[24]'(by decide +kernel)
theorem s71_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_24 :=
  S8FlexTree.price_substep r job71 _ s71_24 context.adm context.deg (by decide +kernel) (DyadicPure237J71K24End27PureD2.paid pe)
def s71_25 := job71.block.steps[25]'(by decide +kernel)
theorem s71_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_25 :=
  S8FlexTree.price_substep r job71 _ s71_25 context.adm context.deg (by decide +kernel) (DyadicPure237J71K24End27PureD2.paid pe)
def s71_26 := job71.block.steps[26]'(by decide +kernel)
theorem s71_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_26 :=
  S8FlexTree.price_substep r job71 _ s71_26 context.adm context.deg (by decide +kernel) (DyadicPure237J71K24End27PureD2.paid pe)
def s71_27 := job71.block.steps[27]'(by decide +kernel)
theorem s71_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_27 :=
  S8FlexTree.price_substep r job71 _ s71_27 context.adm context.deg (by decide +kernel) (DyadicPure237J71K24End27PureD2.paid pe)
def s71_28 := job71.block.steps[28]'(by decide +kernel)
theorem s71_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_28 :=
  S8FlexTree.price_substep r job71 _ s71_28 context.adm context.deg (by decide +kernel) (DyadicPure237J71K28End31PureD2.paid pe)
def s71_29 := job71.block.steps[29]'(by decide +kernel)
theorem s71_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_29 :=
  S8FlexTree.price_substep r job71 _ s71_29 context.adm context.deg (by decide +kernel) (DyadicPure237J71K28End31PureD2.paid pe)
def s71_30 := job71.block.steps[30]'(by decide +kernel)
theorem s71_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_30 :=
  S8FlexTree.price_substep r job71 _ s71_30 context.adm context.deg (by decide +kernel) (DyadicPure237J71K28End31PureD2.paid pe)
def s71_31 := job71.block.steps[31]'(by decide +kernel)
theorem s71_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_31 :=
  S8FlexTree.price_substep r job71 _ s71_31 context.adm context.deg (by decide +kernel) (DyadicPure237J71K28End31PureD2.paid pe)
def s71_32 := job71.block.steps[32]'(by decide +kernel)
theorem s71_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_32 :=
  S8FlexTree.price_substep r job71 _ s71_32 context.adm context.deg (by decide +kernel) (DyadicPure237J71K32End35PureD2.paid pe)
def s71_33 := job71.block.steps[33]'(by decide +kernel)
theorem s71_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_33 :=
  S8FlexTree.price_substep r job71 _ s71_33 context.adm context.deg (by decide +kernel) (DyadicPure237J71K32End35PureD2.paid pe)
def s71_34 := job71.block.steps[34]'(by decide +kernel)
theorem s71_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_34 :=
  S8FlexTree.price_substep r job71 _ s71_34 context.adm context.deg (by decide +kernel) (DyadicPure237J71K32End35PureD2.paid pe)
def s71_35 := job71.block.steps[35]'(by decide +kernel)
theorem s71_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_35 :=
  S8FlexTree.price_substep r job71 _ s71_35 context.adm context.deg (by decide +kernel) (DyadicPure237J71K32End35PureD2.paid pe)
def s71_36 := job71.block.steps[36]'(by decide +kernel)
theorem s71_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_36 :=
  S8FlexTree.price_substep r job71 _ s71_36 context.adm context.deg (by decide +kernel) (DyadicPure237J71K36End39PureD2.paid pe)
def s71_37 := job71.block.steps[37]'(by decide +kernel)
theorem s71_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_37 :=
  S8FlexTree.price_substep r job71 _ s71_37 context.adm context.deg (by decide +kernel) (DyadicPure237J71K36End39PureD2.paid pe)
def s71_38 := job71.block.steps[38]'(by decide +kernel)
theorem s71_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_38 :=
  S8FlexTree.price_substep r job71 _ s71_38 context.adm context.deg (by decide +kernel) (DyadicPure237J71K36End39PureD2.paid pe)
def s71_39 := job71.block.steps[39]'(by decide +kernel)
theorem s71_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_39 :=
  S8FlexTree.price_substep r job71 _ s71_39 context.adm context.deg (by decide +kernel) (DyadicPure237J71K36End39PureD2.paid pe)
def s71_40 := job71.block.steps[40]'(by decide +kernel)
theorem s71_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_40 :=
  S8FlexTree.price_substep r job71 _ s71_40 context.adm context.deg (by decide +kernel) (DyadicPure237J71K40End43PureD2.paid pe)
def s71_41 := job71.block.steps[41]'(by decide +kernel)
theorem s71_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_41 :=
  S8FlexTree.price_substep r job71 _ s71_41 context.adm context.deg (by decide +kernel) (DyadicPure237J71K40End43PureD2.paid pe)
def s71_42 := job71.block.steps[42]'(by decide +kernel)
theorem s71_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_42 :=
  S8FlexTree.price_substep r job71 _ s71_42 context.adm context.deg (by decide +kernel) (DyadicPure237J71K40End43PureD2.paid pe)
def s71_43 := job71.block.steps[43]'(by decide +kernel)
theorem s71_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_43 :=
  S8FlexTree.price_substep r job71 _ s71_43 context.adm context.deg (by decide +kernel) (DyadicPure237J71K40End43PureD2.paid pe)
def s71_44 := job71.block.steps[44]'(by decide +kernel)
theorem s71_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_44 :=
  S8FlexTree.price_substep r job71 _ s71_44 context.adm context.deg (by decide +kernel) (DyadicPure237J71K44End47PureD2.paid pe)
def s71_45 := job71.block.steps[45]'(by decide +kernel)
theorem s71_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_45 :=
  S8FlexTree.price_substep r job71 _ s71_45 context.adm context.deg (by decide +kernel) (DyadicPure237J71K44End47PureD2.paid pe)
def s71_46 := job71.block.steps[46]'(by decide +kernel)
theorem s71_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_46 :=
  S8FlexTree.price_substep r job71 _ s71_46 context.adm context.deg (by decide +kernel) (DyadicPure237J71K44End47PureD2.paid pe)
def s71_47 := job71.block.steps[47]'(by decide +kernel)
theorem s71_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_47 :=
  S8FlexTree.price_substep r job71 _ s71_47 context.adm context.deg (by decide +kernel) (DyadicPure237J71K44End47PureD2.paid pe)
def s71_48 := job71.block.steps[48]'(by decide +kernel)
theorem s71_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_48 :=
  S8FlexTree.price_substep r job71 _ s71_48 context.adm context.deg (by decide +kernel) (DyadicPure237J71K48End51PureD2.paid pe)
def s71_49 := job71.block.steps[49]'(by decide +kernel)
theorem s71_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_49 :=
  S8FlexTree.price_substep r job71 _ s71_49 context.adm context.deg (by decide +kernel) (DyadicPure237J71K48End51PureD2.paid pe)
def s71_50 := job71.block.steps[50]'(by decide +kernel)
theorem s71_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_50 :=
  S8FlexTree.price_substep r job71 _ s71_50 context.adm context.deg (by decide +kernel) (DyadicPure237J71K48End51PureD2.paid pe)
def s71_51 := job71.block.steps[51]'(by decide +kernel)
theorem s71_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_51 :=
  S8FlexTree.price_substep r job71 _ s71_51 context.adm context.deg (by decide +kernel) (DyadicPure237J71K48End51PureD2.paid pe)
def s71_52 := job71.block.steps[52]'(by decide +kernel)
theorem s71_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_52 :=
  S8FlexTree.price_substep r job71 _ s71_52 context.adm context.deg (by decide +kernel) (DyadicPure237J71K52End55PureD2.paid pe)
def s71_53 := job71.block.steps[53]'(by decide +kernel)
theorem s71_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_53 :=
  S8FlexTree.price_substep r job71 _ s71_53 context.adm context.deg (by decide +kernel) (DyadicPure237J71K52End55PureD2.paid pe)
def s71_54 := job71.block.steps[54]'(by decide +kernel)
theorem s71_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_54 :=
  S8FlexTree.price_substep r job71 _ s71_54 context.adm context.deg (by decide +kernel) (DyadicPure237J71K52End55PureD2.paid pe)
def s71_55 := job71.block.steps[55]'(by decide +kernel)
theorem s71_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_55 :=
  S8FlexTree.price_substep r job71 _ s71_55 context.adm context.deg (by decide +kernel) (DyadicPure237J71K52End55PureD2.paid pe)
def s71_56 := job71.block.steps[56]'(by decide +kernel)
theorem s71_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_56 :=
  S8FlexTree.price_substep r job71 _ s71_56 context.adm context.deg (by decide +kernel) (DyadicPure237J71K56End59PureD2.paid pe)
def s71_57 := job71.block.steps[57]'(by decide +kernel)
theorem s71_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_57 :=
  S8FlexTree.price_substep r job71 _ s71_57 context.adm context.deg (by decide +kernel) (DyadicPure237J71K56End59PureD2.paid pe)
def s71_58 := job71.block.steps[58]'(by decide +kernel)
theorem s71_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_58 :=
  S8FlexTree.price_substep r job71 _ s71_58 context.adm context.deg (by decide +kernel) (DyadicPure237J71K56End59PureD2.paid pe)
def s71_59 := job71.block.steps[59]'(by decide +kernel)
theorem s71_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_59 :=
  S8FlexTree.price_substep r job71 _ s71_59 context.adm context.deg (by decide +kernel) (DyadicPure237J71K56End59PureD2.paid pe)
def s71_60 := job71.block.steps[60]'(by decide +kernel)
theorem s71_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_60 :=
  S8FlexTree.price_substep r job71 _ s71_60 context.adm context.deg (by decide +kernel) (DyadicPure237J71K60End63PureD2.paid pe)
def s71_61 := job71.block.steps[61]'(by decide +kernel)
theorem s71_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_61 :=
  S8FlexTree.price_substep r job71 _ s71_61 context.adm context.deg (by decide +kernel) (DyadicPure237J71K60End63PureD2.paid pe)
def s71_62 := job71.block.steps[62]'(by decide +kernel)
theorem s71_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_62 :=
  S8FlexTree.price_substep r job71 _ s71_62 context.adm context.deg (by decide +kernel) (DyadicPure237J71K60End63PureD2.paid pe)
def s71_63 := job71.block.steps[63]'(by decide +kernel)
theorem s71_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_63 :=
  S8FlexTree.price_substep r job71 _ s71_63 context.adm context.deg (by decide +kernel) (DyadicPure237J71K60End63PureD2.paid pe)
def s71_64 := job71.block.steps[64]'(by decide +kernel)
theorem s71_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_64 :=
  S8FlexTree.price_substep r job71 _ s71_64 context.adm context.deg (by decide +kernel) (DyadicPure237J71K64End67PureD2.paid pe)
def s71_65 := job71.block.steps[65]'(by decide +kernel)
theorem s71_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_65 :=
  S8FlexTree.price_substep r job71 _ s71_65 context.adm context.deg (by decide +kernel) (DyadicPure237J71K64End67PureD2.paid pe)
def s71_66 := job71.block.steps[66]'(by decide +kernel)
theorem s71_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_66 :=
  S8FlexTree.price_substep r job71 _ s71_66 context.adm context.deg (by decide +kernel) (DyadicPure237J71K64End67PureD2.paid pe)
def s71_67 := job71.block.steps[67]'(by decide +kernel)
theorem s71_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_67 :=
  S8FlexTree.price_substep r job71 _ s71_67 context.adm context.deg (by decide +kernel) (DyadicPure237J71K64End67PureD2.paid pe)
def s71_68 := job71.block.steps[68]'(by decide +kernel)
theorem s71_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_68 :=
  S8FlexTree.price_substep r job71 _ s71_68 context.adm context.deg (by decide +kernel) (DyadicPure237J71K68End70PureD2.paid pe)
def s71_69 := job71.block.steps[69]'(by decide +kernel)
theorem s71_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_69 :=
  S8FlexTree.price_substep r job71 _ s71_69 context.adm context.deg (by decide +kernel) (DyadicPure237J71K68End70PureD2.paid pe)
def s71_70 := job71.block.steps[70]'(by decide +kernel)
theorem s71_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_70 :=
  pointPaid context.row job71 s71_70 ⟨(31/500),(0),(8897450081543081/31250000000000000),(2081),(1)⟩ ⟨(31/500),(61/50),(22958582679005507/1000000000000000000),(13932303295525587211/1000000000000000000),(7298539196571359/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
theorem paid71 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job71.block.steps, PrimeHeightJob r job71 s := by
  intro s hs
  change s∈[s71_0,s71_1,s71_2,s71_3,s71_4,s71_5,s71_6,s71_7,s71_8,s71_9,s71_10,s71_11,s71_12,s71_13,s71_14,s71_15,s71_16,s71_17,s71_18,s71_19,s71_20,s71_21,s71_22,s71_23,s71_24,s71_25,s71_26,s71_27,s71_28,s71_29,s71_30,s71_31,s71_32,s71_33,s71_34,s71_35,s71_36,s71_37,s71_38,s71_39,s71_40,s71_41,s71_42,s71_43,s71_44,s71_45,s71_46,s71_47,s71_48,s71_49,s71_50,s71_51,s71_52,s71_53,s71_54,s71_55,s71_56,s71_57,s71_58,s71_59,s71_60,s71_61,s71_62,s71_63,s71_64,s71_65,s71_66,s71_67,s71_68,s71_69,s71_70] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s71_0_paid pe
  · exact s71_1_paid pe
  · exact s71_2_paid pe
  · exact s71_3_paid pe
  · exact s71_4_paid pe
  · exact s71_5_paid pe
  · exact s71_6_paid pe
  · exact s71_7_paid pe
  · exact s71_8_paid pe
  · exact s71_9_paid pe
  · exact s71_10_paid pe
  · exact s71_11_paid pe
  · exact s71_12_paid pe
  · exact s71_13_paid pe
  · exact s71_14_paid pe
  · exact s71_15_paid pe
  · exact s71_16_paid pe
  · exact s71_17_paid pe
  · exact s71_18_paid pe
  · exact s71_19_paid pe
  · exact s71_20_paid pe
  · exact s71_21_paid pe
  · exact s71_22_paid pe
  · exact s71_23_paid pe
  · exact s71_24_paid pe
  · exact s71_25_paid pe
  · exact s71_26_paid pe
  · exact s71_27_paid pe
  · exact s71_28_paid pe
  · exact s71_29_paid pe
  · exact s71_30_paid pe
  · exact s71_31_paid pe
  · exact s71_32_paid pe
  · exact s71_33_paid pe
  · exact s71_34_paid pe
  · exact s71_35_paid pe
  · exact s71_36_paid pe
  · exact s71_37_paid pe
  · exact s71_38_paid pe
  · exact s71_39_paid pe
  · exact s71_40_paid pe
  · exact s71_41_paid pe
  · exact s71_42_paid pe
  · exact s71_43_paid pe
  · exact s71_44_paid pe
  · exact s71_45_paid pe
  · exact s71_46_paid pe
  · exact s71_47_paid pe
  · exact s71_48_paid pe
  · exact s71_49_paid pe
  · exact s71_50_paid pe
  · exact s71_51_paid pe
  · exact s71_52_paid pe
  · exact s71_53_paid pe
  · exact s71_54_paid pe
  · exact s71_55_paid pe
  · exact s71_56_paid pe
  · exact s71_57_paid pe
  · exact s71_58_paid pe
  · exact s71_59_paid pe
  · exact s71_60_paid pe
  · exact s71_61_paid pe
  · exact s71_62_paid pe
  · exact s71_63_paid pe
  · exact s71_64_paid pe
  · exact s71_65_paid pe
  · exact s71_66_paid pe
  · exact s71_67_paid pe
  · exact s71_68_paid pe
  · exact s71_69_paid pe
  · exact s71_70_paid pe
#print axioms paid71
end
end ClosedCusp.Dyadic237.Exec
