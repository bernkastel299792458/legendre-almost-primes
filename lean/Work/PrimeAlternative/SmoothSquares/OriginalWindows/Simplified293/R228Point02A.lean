import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Kept
import PrimeAlternative.SmoothSquares.OriginalWindows.Simplified293.R228Ledger
import RowWheel
import S8.Medium293.R228Small
import S8.RealRows.HighGrid
import S8.SumWheel293
import S9High.Substep

namespace ClosedCusp.Simplified293Row228.Point40
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s62_0 := job62.block.steps[0]'(by decide +kernel)
/-- plan block 62 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b062_0 : PairBlock :=
  ⟨.square (10251/83200) (24641826923076923/200000000000000000) (1659/1250) (1000315369787232321/1000000000000000000),
   ⟨(180106703539/250000000000), (2313/3200), (1000000000000000001/1000000000000000000), (21/50), (28879/500000), (3367873143190221/31250000000000000), (12752375618936593/125000000000000000), 1, 941, (138944085250582569/500000000000000000), 20, [((180106703539/500000000000), (-346573590279972143/500000000000000000))]⟩,
   (10251/83200), 700, (0)⟩

theorem b062_0_check : b062_0.check r 230 = true := by decide +kernel

theorem b062_0_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((24641826923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1659/1250):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10251/83200):ℚ)*ℓ)) (Real.exp (((10251/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (10251/83200) (2964/25) (1659/1250) (7679314450996544473359435853/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (10251/83200) (2964/25) (1659/1250) (7679314450996544473359435853/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s62_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_0 :=
  LocalHeight.absolute pe context job62 s62_0 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(87553277997127117/500000000000000000),(7445676830544706377/1000000000000000000),(8247764728218213/100000000000000000)⟩ ⟨(10251/83200),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_1 := job62.block.steps[1]'(by decide +kernel)
theorem s62_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_1 :=
  LocalHeight.absolute pe context job62 s62_1 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(188697401174620039/1000000000000000000),(7445676830544706377/1000000000000000000),(17775825249690149/200000000000000000)⟩ ⟨(10251/83200),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_2 := job62.block.steps[2]'(by decide +kernel)
theorem s62_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_2 :=
  LocalHeight.absolute pe context job62 s62_2 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(203343095910263109/1000000000000000000),(7445676830544706377/1000000000000000000),(95777454170841709/1000000000000000000)⟩ ⟨(10251/83200),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_3 := job62.block.steps[3]'(by decide +kernel)
theorem s62_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_3 :=
  LocalHeight.absolute pe context job62 s62_3 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(13695344502951963/62500000000000000),(7445676830544706377/1000000000000000000),(20642238767750227/200000000000000000)⟩ ⟨(10251/83200),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_4 := job62.block.steps[4]'(by decide +kernel)
theorem s62_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_4 :=
  LocalHeight.absolute pe context job62 s62_4 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(118066437945724961/500000000000000000),(7445676830544706377/1000000000000000000),(111221901081426957/1000000000000000000)⟩ ⟨(10251/83200),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_5 := job62.block.steps[5]'(by decide +kernel)
theorem s62_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_5 :=
  LocalHeight.absolute pe context job62 s62_5 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(63615065352075909/250000000000000000),(7445676830544706377/1000000000000000000),(119854357071899603/1000000000000000000)⟩ ⟨(10251/83200),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_6 := job62.block.steps[6]'(by decide +kernel)
theorem s62_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_6 :=
  LocalHeight.absolute pe context job62 s62_6 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(137105060850882431/500000000000000000),(7445676830544706377/1000000000000000000),(32289204665278927/250000000000000000)⟩ ⟨(10251/83200),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_7 := job62.block.steps[7]'(by decide +kernel)
theorem s62_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_7 :=
  LocalHeight.absolute pe context job62 s62_7 b062_0 (10251/83200) (1000315369787232321/1000000000000000000) ⟨(24641826923076923/200000000000000000),(1659/1250),(73873215436030193/250000000000000000),(7445676830544706377/1000000000000000000),(8698830508855243/62500000000000000)⟩ ⟨(10251/83200),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b062_0_check rfl (b062_0_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_8 := job62.block.steps[8]'(by decide +kernel)
/-- plan block 62 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b062_1 : PairBlock :=
  ⟨.square (10147/83200) (24391826923076923/200000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(2313/3200), (2321/3200), (1000000000000000001/1000000000000000000), (21/50), (57133/1000000), (19289242272847791/250000000000000000), (104570252575717403/1000000000000000000), 1, 874, (35946458102396049/125000000000000000), 20, [((2313/6400), (-346573590279972143/500000000000000000))]⟩,
   (10147/83200), 700, (0)⟩

theorem b062_1_check : b062_1.check r 230 = true := by decide +kernel

theorem b062_1_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((24391826923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10147/83200):ℚ)*ℓ)) (Real.exp (((10147/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (10147/83200) (2964/25) (6633/5000) (1613639790075769044255983113/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (10147/83200) (2964/25) (6633/5000) (1613639790075769044255983113/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s62_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_8 :=
  LocalHeight.absolute pe context job62 s62_8 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(87553277997127117/500000000000000000),(469744303564793687/62500000000000000),(42019924402706387/500000000000000000)⟩ ⟨(10147/83200),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_9 := job62.block.steps[9]'(by decide +kernel)
theorem s62_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_9 :=
  LocalHeight.absolute pe context job62 s62_9 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(188697401174620039/1000000000000000000),(469744303564793687/62500000000000000),(45281288797689957/500000000000000000)⟩ ⟨(10147/83200),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_10 := job62.block.steps[10]'(by decide +kernel)
theorem s62_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_10 :=
  LocalHeight.absolute pe context job62 s62_10 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(203343095910263109/1000000000000000000),(469744303564793687/62500000000000000),(97591566111801083/1000000000000000000)⟩ ⟨(10147/83200),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_11 := job62.block.steps[11]'(by decide +kernel)
theorem s62_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_11 :=
  LocalHeight.absolute pe context job62 s62_11 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(13695344502951963/62500000000000000),(469744303564793687/62500000000000000),(26291526889578941/250000000000000000)⟩ ⟨(10147/83200),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_12 := job62.block.steps[12]'(by decide +kernel)
theorem s62_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_12 :=
  LocalHeight.absolute pe context job62 s62_12 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(118066437945724961/500000000000000000),(469744303564793687/62500000000000000),(113328544869307519/1000000000000000000)⟩ ⟨(10147/83200),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_13 := job62.block.steps[13]'(by decide +kernel)
theorem s62_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_13 :=
  LocalHeight.absolute pe context job62 s62_13 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(63615065352075909/250000000000000000),(469744303564793687/62500000000000000),(122124507413882021/1000000000000000000)⟩ ⟨(10147/83200),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_14 := job62.block.steps[14]'(by decide +kernel)
theorem s62_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_14 :=
  LocalHeight.absolute pe context job62 s62_14 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(137105060850882431/500000000000000000),(469744303564793687/62500000000000000),(2056299469868071/15625000000000000)⟩ ⟨(10147/83200),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_15 := job62.block.steps[15]'(by decide +kernel)
theorem s62_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_15 :=
  LocalHeight.absolute pe context job62 s62_15 b062_1 (10147/83200) (1000315369787232321/1000000000000000000) ⟨(24391826923076923/200000000000000000),(6633/5000),(73873215436030193/250000000000000000),(469744303564793687/62500000000000000),(70908754052788007/500000000000000000)⟩ ⟨(10147/83200),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b062_1_check rfl (b062_1_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_16 := job62.block.steps[16]'(by decide +kernel)
/-- plan block 62 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b062_2 : PairBlock :=
  ⟨.square (10043/83200) (24141826923076923/200000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(2321/3200), (2329/3200), (1000000000000000001/1000000000000000000), (21/50), (14127/250000), (143051223415947/3125000000000000), (1339816258861351/12500000000000000), 1, 812, (298098572692531999/1000000000000000000), 20, [((2321/6400), (-346573590279972143/500000000000000000))]⟩,
   (10043/83200), 700, (0)⟩

theorem b062_2_check : b062_2.check r 230 = true := by decide +kernel

theorem b062_2_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((24141826923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((10043/83200):ℚ)*ℓ)) (Real.exp (((10043/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (10043/83200) (2964/25) (6633/5000) (8476776764161130923731561799/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (10043/83200) (2964/25) (6633/5000) (8476776764161130923731561799/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s62_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_16 :=
  LocalHeight.absolute pe context job62 s62_16 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(87553277997127117/500000000000000000),(7587189639299231709/1000000000000000000),(10705035810141849/125000000000000000)⟩ ⟨(10043/83200),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_17 := job62.block.steps[17]'(by decide +kernel)
theorem s62_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_17 :=
  LocalHeight.absolute pe context job62 s62_17 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(188697401174620039/1000000000000000000),(7587189639299231709/1000000000000000000),(11535904097852811/125000000000000000)⟩ ⟨(10043/83200),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_18 := job62.block.steps[18]'(by decide +kernel)
theorem s62_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_18 :=
  LocalHeight.absolute pe context job62 s62_18 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(203343095910263109/1000000000000000000),(7587189639299231709/1000000000000000000),(49725039958775781/500000000000000000)⟩ ⟨(10043/83200),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_19 := job62.block.steps[19]'(by decide +kernel)
theorem s62_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_19 :=
  LocalHeight.absolute pe context job62 s62_19 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(13695344502951963/62500000000000000),(7587189639299231709/1000000000000000000),(107168869380687369/1000000000000000000)⟩ ⟨(10043/83200),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_20 := job62.block.steps[20]'(by decide +kernel)
theorem s62_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_20 :=
  LocalHeight.absolute pe context job62 s62_20 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(118066437945724961/500000000000000000),(7587189639299231709/1000000000000000000),(57743375238393639/500000000000000000)⟩ ⟨(10043/83200),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_21 := job62.block.steps[21]'(by decide +kernel)
theorem s62_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_21 :=
  LocalHeight.absolute pe context job62 s62_21 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(63615065352075909/250000000000000000),(7587189639299231709/1000000000000000000),(124450221531320809/1000000000000000000)⟩ ⟨(10043/83200),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_22 := job62.block.steps[22]'(by decide +kernel)
theorem s62_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_22 :=
  LocalHeight.absolute pe context job62 s62_22 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(137105060850882431/500000000000000000),(7587189639299231709/1000000000000000000),(13410938982396833/100000000000000000)⟩ ⟨(10043/83200),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_23 := job62.block.steps[23]'(by decide +kernel)
theorem s62_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_23 :=
  LocalHeight.absolute pe context job62 s62_23 b062_2 (10043/83200) (1000315369787232321/1000000000000000000) ⟨(24141826923076923/200000000000000000),(6633/5000),(73873215436030193/250000000000000000),(7587189639299231709/1000000000000000000),(144518251696568267/1000000000000000000)⟩ ⟨(10043/83200),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b062_2_check rfl (b062_2_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_24 := job62.block.steps[24]'(by decide +kernel)
/-- plan block 62 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b062_3 : PairBlock :=
  ⟨.square (9939/83200) (23891826923076923/200000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(2329/3200), (2337/3200), (1000000000000000001/1000000000000000000), (21/50), (55883/1000000), (3402765459317349/250000000000000000), (109865744846894217/1000000000000000000), 1, 754, (309680418754996523/1000000000000000000), 20, [((2329/6400), (-346573590279972143/500000000000000000))]⟩,
   (9939/83200), 700, (0)⟩

theorem b062_3_check : b062_3.check r 230 = true := by decide +kernel

theorem b062_3_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23891826923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9939/83200):ℚ)*ℓ)) (Real.exp (((9939/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9939/83200) (2964/25) (6633/5000) (4453022586041215611425112291/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9939/83200) (2964/25) (6633/5000) (4453022586041215611425112291/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s62_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_24 :=
  LocalHeight.absolute pe context job62 s62_24 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(87553277997127117/500000000000000000),(478739713700842119/62500000000000000),(8728688091591873/100000000000000000)⟩ ⟨(9939/83200),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_25 := job62.block.steps[25]'(by decide +kernel)
theorem s62_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_25 :=
  LocalHeight.absolute pe context job62 s62_25 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(188697401174620039/1000000000000000000),(478739713700842119/62500000000000000),(94061627172958953/1000000000000000000)⟩ ⟨(9939/83200),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_26 := job62.block.steps[26]'(by decide +kernel)
theorem s62_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_26 :=
  LocalHeight.absolute pe context job62 s62_26 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(203343095910263109/1000000000000000000),(478739713700842119/62500000000000000),(10136219341996413/100000000000000000)⟩ ⟨(9939/83200),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_27 := job62.block.steps[27]'(by decide +kernel)
theorem s62_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_27 :=
  LocalHeight.absolute pe context job62 s62_27 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(13695344502951963/62500000000000000),(478739713700842119/62500000000000000),(109229391024822677/1000000000000000000)⟩ ⟨(9939/83200),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_28 := job62.block.steps[28]'(by decide +kernel)
theorem s62_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_28 :=
  LocalHeight.absolute pe context job62 s62_28 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(118066437945724961/500000000000000000),(478739713700842119/62500000000000000),(117707198918050357/1000000000000000000)⟩ ⟨(9939/83200),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_29 := job62.block.steps[29]'(by decide +kernel)
theorem s62_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_29 :=
  LocalHeight.absolute pe context job62 s62_29 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(63615065352075909/250000000000000000),(478739713700842119/62500000000000000),(63421504721128089/500000000000000000)⟩ ⟨(9939/83200),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_30 := job62.block.steps[30]'(by decide +kernel)
theorem s62_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_30 :=
  LocalHeight.absolute pe context job62 s62_30 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(137105060850882431/500000000000000000),(478739713700842119/62500000000000000),(13668789328314417/100000000000000000)⟩ ⟨(9939/83200),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_31 := job62.block.steps[31]'(by decide +kernel)
theorem s62_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_31 :=
  LocalHeight.absolute pe context job62 s62_31 b062_3 (9939/83200) (1000315369787232321/1000000000000000000) ⟨(23891826923076923/200000000000000000),(6633/5000),(73873215436030193/250000000000000000),(478739713700842119/62500000000000000),(73648442481529477/500000000000000000)⟩ ⟨(9939/83200),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b062_3_check rfl (b062_3_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_32 := job62.block.steps[32]'(by decide +kernel)
/-- plan block 62 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b062_4 : PairBlock :=
  ⟨.square (195786992307692307692308037/1645283555555555555555558400) (29749733966310413/250000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(2337/3200), (731232897501/1000000000000), (1000000000000000001/1000000000000000000), (21/50), (55653/1000000), (393201290028249/250000000000000000), (110868932903323917/1000000000000000000), 1, 733, (3929682596173583/12500000000000000), 20, [((2337/6400), (-346573590279972143/500000000000000000))]⟩,
   (195786992307692307692308037/1645283555555555555555558400), 700, (0)⟩

theorem b062_4_check : b062_4.check r 230 = true := by decide +kernel

theorem b062_4_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((29749733966310413/250000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((195786992307692307692308037/1645283555555555555555558400):ℚ)*ℓ)) (Real.exp (((195786992307692307692308037/1645283555555555555555558400):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (195786992307692307692308037/1645283555555555555555558400) (2964/25) (6633/5000) (4534750896846212586171236823/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (195786992307692307692308037/1645283555555555555555558400) (2964/25) (6633/5000) (4534750896846212586171236823/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s62_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_32 :=
  LocalHeight.absolute pe context job62 s62_32 b062_4 (195786992307692307692308037/1645283555555555555555558400) (1000315369787232321/1000000000000000000) ⟨(29749733966310413/250000000000000000),(6633/5000),(255503369634900689/1000000000000000000),(1537386442828431061/200000000000000000),(25652998382375997/200000000000000000)⟩ ⟨(195786992307692307692308037/1645283555555555555555558400),0,(1166663865011730399/1000000000000000000),(1000000),(2)⟩
    b062_4_check rfl (b062_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_33 := job62.block.steps[33]'(by decide +kernel)
theorem s62_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_33 :=
  LocalHeight.absolute pe context job62 s62_33 b062_4 (195786992307692307692308037/1645283555555555555555558400) (1000315369787232321/1000000000000000000) ⟨(29749733966310413/250000000000000000),(6633/5000),(275334190474547927/1000000000000000000),(1537386442828431061/200000000000000000),(69110121257394821/500000000000000000)⟩ ⟨(195786992307692307692308037/1645283555555555555555558400),0,(121109302512683003/100000000000000000),(1000000),(2)⟩
    b062_4_check rfl (b062_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s62_34 := job62.block.steps[34]'(by decide +kernel)
theorem s62_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job62 s62_34 :=
  LocalHeight.absolute pe context job62 s62_34 b062_4 (195786992307692307692308037/1645283555555555555555558400) (1000315369787232321/1000000000000000000) ⟨(29749733966310413/250000000000000000),(6633/5000),(73873215436030193/250000000000000000),(1537386442828431061/200000000000000000),(37085019246308553/250000000000000000)⟩ ⟨(195786992307692307692308037/1645283555555555555555558400),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b062_4_check rfl (b062_4_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
theorem paid62 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job62.block.steps, PrimeHeightJob r job62 s := by
  intro s hs
  change s∈[s62_0,s62_1,s62_2,s62_3,s62_4,s62_5,s62_6,s62_7,s62_8,s62_9,s62_10,s62_11,s62_12,s62_13,s62_14,s62_15,s62_16,s62_17,s62_18,s62_19,s62_20,s62_21,s62_22,s62_23,s62_24,s62_25,s62_26,s62_27,s62_28,s62_29,s62_30,s62_31,s62_32,s62_33,s62_34] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s62_0_paid pe
  · exact s62_1_paid pe
  · exact s62_2_paid pe
  · exact s62_3_paid pe
  · exact s62_4_paid pe
  · exact s62_5_paid pe
  · exact s62_6_paid pe
  · exact s62_7_paid pe
  · exact s62_8_paid pe
  · exact s62_9_paid pe
  · exact s62_10_paid pe
  · exact s62_11_paid pe
  · exact s62_12_paid pe
  · exact s62_13_paid pe
  · exact s62_14_paid pe
  · exact s62_15_paid pe
  · exact s62_16_paid pe
  · exact s62_17_paid pe
  · exact s62_18_paid pe
  · exact s62_19_paid pe
  · exact s62_20_paid pe
  · exact s62_21_paid pe
  · exact s62_22_paid pe
  · exact s62_23_paid pe
  · exact s62_24_paid pe
  · exact s62_25_paid pe
  · exact s62_26_paid pe
  · exact s62_27_paid pe
  · exact s62_28_paid pe
  · exact s62_29_paid pe
  · exact s62_30_paid pe
  · exact s62_31_paid pe
  · exact s62_32_paid pe
  · exact s62_33_paid pe
  · exact s62_34_paid pe
#print axioms paid62
def s63_0 := job63.block.steps[0]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_5 : PairBlock :=
  ⟨.square (9809/83200) (23579326923076923/200000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(292493159/400000000), (2347/3200), (1000000000000000001/1000000000000000000), (21/50), (27551/500000), (-1732229211314871/62500000000000000), (28327409737104957/250000000000000000), 1, 687, (162887187003980481/500000000000000000), 20, [((292493159/800000000), (-346573590279972143/500000000000000000))]⟩,
   (9809/83200), 700, (0)⟩

theorem b063_5_check : b063_5.check r 230 = true := by decide +kernel

theorem b063_5_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23579326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9809/83200):ℚ)*ℓ)) (Real.exp (((9809/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9809/83200) (2964/25) (6633/5000) (1894665615091513821549598061/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9809/83200) (2964/25) (6633/5000) (1894665615091513821549598061/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_0 :=
  LocalHeight.absolute pe context job63 s63_0 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(87553277997127117/500000000000000000),(24226945711384963/3125000000000000),(89412770344680929/1000000000000000000)⟩ ⟨(9809/83200),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_1 := job63.block.steps[1]'(by decide +kernel)
theorem s63_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_1 :=
  LocalHeight.absolute pe context job63 s63_1 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(188697401174620039/1000000000000000000),(24226945711384963/3125000000000000),(48176258450363349/500000000000000000)⟩ ⟨(9809/83200),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_2 := job63.block.steps[2]'(by decide +kernel)
theorem s63_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_2 :=
  LocalHeight.absolute pe context job63 s63_2 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(203343095910263109/1000000000000000000),(24226945711384963/3125000000000000),(3244715309302399/31250000000000000)⟩ ⟨(9809/83200),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_3 := job63.block.steps[3]'(by decide +kernel)
theorem s63_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_3 :=
  LocalHeight.absolute pe context job63 s63_3 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(13695344502951963/62500000000000000),(24226945711384963/3125000000000000),(111889694672440523/1000000000000000000)⟩ ⟨(9809/83200),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_4 := job63.block.steps[4]'(by decide +kernel)
theorem s63_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_4 :=
  LocalHeight.absolute pe context job63 s63_4 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(118066437945724961/500000000000000000),(24226945711384963/3125000000000000),(120573981271175511/1000000000000000000)⟩ ⟨(9809/83200),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_5 := job63.block.steps[5]'(by decide +kernel)
theorem s63_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_5 :=
  LocalHeight.absolute pe context job63 s63_5 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(63615065352075909/250000000000000000),(24226945711384963/3125000000000000),(129932296286466219/1000000000000000000)⟩ ⟨(9809/83200),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_6 := job63.block.steps[6]'(by decide +kernel)
theorem s63_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_6 :=
  LocalHeight.absolute pe context job63 s63_6 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(137105060850882431/500000000000000000),(24226945711384963/3125000000000000),(7000847712038667/50000000000000000)⟩ ⟨(9809/83200),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_7 := job63.block.steps[7]'(by decide +kernel)
theorem s63_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_7 :=
  LocalHeight.absolute pe context job63 s63_7 b063_5 (9809/83200) (1000315369787232321/1000000000000000000) ⟨(23579326923076923/200000000000000000),(6633/5000),(73873215436030193/250000000000000000),(24226945711384963/3125000000000000),(75442165016615853/500000000000000000)⟩ ⟨(9809/83200),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b063_5_check rfl (b063_5_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_8 := job63.block.steps[8]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_6 : PairBlock :=
  ⟨.square (1941/16640) (23329326923076923/200000000000000000) (6633/5000) (1000315369787232321/1000000000000000000),
   ⟨(2347/3200), (471/640), (1000000000000000001/1000000000000000000), (21/50), (54477/1000000), (-3857428437476409/62500000000000000), (29035809479158803/250000000000000000), 1, 638, (21246622132412619/62500000000000000), 20, [((2347/6400), (-346573590279972143/500000000000000000))]⟩,
   (1941/16640), 700, (0)⟩

theorem b063_6_check : b063_6.check r 230 = true := by decide +kernel

theorem b063_6_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23329326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((6633/5000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1941/16640):ℚ)*ℓ)) (Real.exp (((1941/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1941/16640) (2964/25) (6633/5000) (311033198840272682691675441/31250000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1941/16640) (2964/25) (6633/5000) (311033198840272682691675441/31250000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_8 :=
  LocalHeight.absolute pe context job63 s63_8 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(87553277997127117/500000000000000000),(3914243378554953649/500000000000000000),(91169904147203671/1000000000000000000)⟩ ⟨(1941/16640),0,(965825425002995089/1000000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_9 := job63.block.steps[9]'(by decide +kernel)
theorem s63_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_9 :=
  LocalHeight.absolute pe context job63 s63_9 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(188697401174620039/1000000000000000000),(3914243378554953649/500000000000000000),(49123015069981289/500000000000000000)⟩ ⟨(1941/16640),0,(62662888107210011/62500000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_10 := job63.block.steps[10]'(by decide +kernel)
theorem s63_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_10 :=
  LocalHeight.absolute pe context job63 s63_10 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(203343095910263109/1000000000000000000),(3914243378554953649/500000000000000000),(21174273524907477/200000000000000000)⟩ ⟨(1941/16640),0,(4163150754730581/4000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_11 := job63.block.steps[11]'(by decide +kernel)
theorem s63_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_11 :=
  LocalHeight.absolute pe context job63 s63_11 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(13695344502951963/62500000000000000),(3914243378554953649/500000000000000000),(114088543493531657/1000000000000000000)⟩ ⟨(1941/16640),0,(1080423203463794981/1000000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_12 := job63.block.steps[12]'(by decide +kernel)
theorem s63_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_12 :=
  LocalHeight.absolute pe context job63 s63_12 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(118066437945724961/500000000000000000),(3914243378554953649/500000000000000000),(122943493113606977/1000000000000000000)⟩ ⟨(1941/16640),0,(224313625396640121/200000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_13 := job63.block.steps[13]'(by decide +kernel)
theorem s63_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_13 :=
  LocalHeight.absolute pe context job63 s63_13 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(63615065352075909/250000000000000000),(3914243378554953649/500000000000000000),(132485717111749167/1000000000000000000)⟩ ⟨(1941/16640),0,(582139970444811709/500000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_14 := job63.block.steps[14]'(by decide +kernel)
theorem s63_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_14 :=
  LocalHeight.absolute pe context job63 s63_14 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(137105060850882431/500000000000000000),(3914243378554953649/500000000000000000),(142768558091927011/1000000000000000000)⟩ ⟨(1941/16640),0,(1208618315861118491/1000000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_15 := job63.block.steps[15]'(by decide +kernel)
theorem s63_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_15 :=
  LocalHeight.absolute pe context job63 s63_15 b063_6 (1941/16640) (1000315369787232321/1000000000000000000) ⟨(23329326923076923/200000000000000000),(6633/5000),(73873215436030193/250000000000000000),(3914243378554953649/500000000000000000),(30769899765807033/200000000000000000)⟩ ⟨(1941/16640),0,(1254645194968148843/1000000000000000000),(1000000),(2)⟩
    b063_6_check rfl (b063_6_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_16 := job63.block.steps[16]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_7 : PairBlock :=
  ⟨.square (9601/83200) (23079326923076923/200000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(471/640), (2363/3200), (1000000000000000001/1000000000000000000), (21/50), (13463/250000), (-12071547473123163/125000000000000000), (59523849157707721/500000000000000000), 1, 592, (355660983606419323/1000000000000000000), 20, [((471/1280), (-346573590279972143/500000000000000000))]⟩,
   (9601/83200), 700, (0)⟩

theorem b063_7_check : b063_7.check r 230 = true := by decide +kernel

theorem b063_7_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((23079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9601/83200):ℚ)*ℓ)) (Real.exp (((9601/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9601/83200) (2964/25) (53/40) (10457090645492847563988419237/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9601/83200) (2964/25) (53/40) (10457090645492847563988419237/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_16 :=
  LocalHeight.absolute pe context job63 s63_16 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(175121585681708721/1000000000000000000),(7906686554583655297/1000000000000000000),(2906473705322819/31250000000000000)⟩ ⟨(9601/83200),0,(965825425002995089/1000000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_17 := job63.block.steps[17]'(by decide +kernel)
theorem s63_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_17 :=
  LocalHeight.absolute pe context job63 s63_17 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(188713597386960721/1000000000000000000),(7906686554583655297/1000000000000000000),(50112941269409051/500000000000000000)⟩ ⟨(9601/83200),0,(62662888107210011/62500000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_18 := job63.block.steps[18]'(by decide +kernel)
theorem s63_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_18 :=
  LocalHeight.absolute pe context job63 s63_18 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(203360549186984851/1000000000000000000),(7906686554583655297/1000000000000000000),(10800488570015777/100000000000000000)⟩ ⟨(9601/83200),0,(4163150754730581/4000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_19 := job63.block.steps[19]'(by decide +kernel)
theorem s63_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_19 :=
  LocalHeight.absolute pe context job63 s63_19 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(219144319955026033/1000000000000000000),(7906686554583655297/1000000000000000000),(116387653963398093/1000000000000000000)⟩ ⟨(9601/83200),0,(1080423203463794981/1000000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_20 := job63.block.steps[20]'(by decide +kernel)
theorem s63_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_20 :=
  LocalHeight.absolute pe context job63 s63_20 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(29519142946202511/125000000000000000),(7906686554583655297/1000000000000000000),(31355262095990321/250000000000000000)⟩ ⟨(9601/83200),0,(224313625396640121/200000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_21 := job63.block.steps[21]'(by decide +kernel)
theorem s63_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_21 :=
  LocalHeight.absolute pe context job63 s63_21 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(254482102156508857/1000000000000000000),(7906686554583655297/1000000000000000000),(16894445890582721/125000000000000000)⟩ ⟨(9601/83200),0,(582139970444811709/500000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_22 := job63.block.steps[22]'(by decide +kernel)
theorem s63_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_22 :=
  LocalHeight.absolute pe context job63 s63_22 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(274233657613385267/1000000000000000000),(7906686554583655297/1000000000000000000),(72822813874377253/500000000000000000)⟩ ⟨(9601/83200),0,(1208618315861118491/1000000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_23 := job63.block.steps[23]'(by decide +kernel)
theorem s63_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_23 :=
  LocalHeight.absolute pe context job63 s63_23 b063_7 (9601/83200) (1000315369787232321/1000000000000000000) ⟨(23079326923076923/200000000000000000),(53/40),(147759112194389607/500000000000000000),(7906686554583655297/1000000000000000000),(78474935711538689/500000000000000000)⟩ ⟨(9601/83200),0,(1254645194968148843/1000000000000000000),(874515),(2)⟩
    b063_7_check rfl (b063_7_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_24 := job63.block.steps[24]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_8 : PairBlock :=
  ⟨.square (9497/83200) (22829326923076923/200000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(2363/3200), (2371/3200), (1000000000000000001/1000000000000000000), (21/50), (53227/1000000), (-33074376651288291/250000000000000000), (122024792217096097/1000000000000000000), 1, 550, (18630986622416173/50000000000000000), 20, [((2363/6400), (-346573590279972143/500000000000000000))]⟩,
   (9497/83200), 700, (0)⟩

theorem b063_8_check : b063_8.check r 230 = true := by decide +kernel

theorem b063_8_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9497/83200):ℚ)*ℓ)) (Real.exp (((9497/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9497/83200) (2964/25) (53/40) (13733303979861307138922123/1250000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9497/83200) (2964/25) (53/40) (13733303979861307138922123/1250000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_24 :=
  LocalHeight.absolute pe context job63 s63_24 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(87570359697082257/500000000000000000),(3992805605284792047/500000000000000000),(9488213481892981/100000000000000000)⟩ ⟨(9497/83200),0,(965825425002995089/1000000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_25 := job63.block.steps[25]'(by decide +kernel)
theorem s63_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_25 :=
  LocalHeight.absolute pe context job63 s63_25 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(94367108078513749/500000000000000000),(3992805605284792047/500000000000000000),(20449276906364907/200000000000000000)⟩ ⟨(9497/83200),0,(62662888107210011/62500000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_26 := job63.block.steps[26]'(by decide +kernel)
theorem s63_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_26 :=
  LocalHeight.absolute pe context job63 s63_26 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(10169138413849183/50000000000000000),(3992805605284792047/500000000000000000),(110182208376534117/1000000000000000000)⟩ ⟨(9497/83200),0,(4163150754730581/4000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_27 := job63.block.steps[27]'(by decide +kernel)
theorem s63_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_27 :=
  LocalHeight.absolute pe context job63 s63_27 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(6849008236666561/31250000000000000),(3992805605284792047/500000000000000000),(29683492228889843/250000000000000000)⟩ ⟨(9497/83200),0,(1080423203463794981/1000000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_28 := job63.block.steps[28]'(by decide +kernel)
theorem s63_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_28 :=
  LocalHeight.absolute pe context job63 s63_28 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(236178945564999489/1000000000000000000),(3992805605284792047/500000000000000000),(15993683987372623/125000000000000000)⟩ ⟨(9497/83200),0,(224313625396640121/200000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_29 := job63.block.steps[29]'(by decide +kernel)
theorem s63_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_29 :=
  LocalHeight.absolute pe context job63 s63_29 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(254509906766368081/1000000000000000000),(3992805605284792047/500000000000000000),(137880233506477139/1000000000000000000)⟩ ⟨(9497/83200),0,(582139970444811709/500000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_30 := job63.block.steps[30]'(by decide +kernel)
theorem s63_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_30 :=
  LocalHeight.absolute pe context job63 s63_30 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(2142684533359949/7812500000000000),(3992805605284792047/500000000000000000),(148581768331253803/1000000000000000000)⟩ ⟨(9497/83200),0,(1208618315861118491/1000000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_31 := job63.block.steps[31]'(by decide +kernel)
theorem s63_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_31 :=
  LocalHeight.absolute pe context job63 s63_31 b063_8 (9497/83200) (1000315369787232321/1000000000000000000) ⟨(22829326923076923/200000000000000000),(53/40),(73887628147120703/250000000000000000),(3992805605284792047/500000000000000000),(32022779943153049/200000000000000000)⟩ ⟨(9497/83200),0,(1254645194968148843/1000000000000000000),(754058),(2)⟩
    b063_8_check rfl (b063_8_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_32 := job63.block.steps[32]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_9 : PairBlock :=
  ⟨.square (9393/83200) (22579326923076923/200000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(2371/3200), (2379/3200), (1000000000000000001/1000000000000000000), (21/50), (26301/500000), (-42229008027718479/250000000000000000), (125076336009239493/1000000000000000000), 0, 511, (391146808316376661/1000000000000000000), 20, [((2371/6400), (-346573590279972143/500000000000000000))]⟩,
   (9393/83200), 700, (0)⟩

theorem b063_9_check : b063_9.check r 230 = true := by decide +kernel

theorem b063_9_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22579326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9393/83200):ℚ)*ℓ)) (Real.exp (((9393/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9393/83200) (2964/25) (53/40) (1154301253973749808295337821/100000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9393/83200) (2964/25) (53/40) (1154301253973749808295337821/100000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_32 :=
  LocalHeight.absolute pe context job63 s63_32 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(175162910457461271/1000000000000000000),(2016531851845607179/250000000000000000),(2420396517418137/25000000000000000)⟩ ⟨(9393/83200),0,(965825425002995089/1000000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_33 := job63.block.steps[33]'(by decide +kernel)
theorem s63_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_33 :=
  LocalHeight.absolute pe context job63 s63_33 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(94379064786672457/500000000000000000),(2016531851845607179/250000000000000000),(104330195989666963/1000000000000000000)⟩ ⟨(9393/83200),0,(62662888107210011/62500000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_34 := job63.block.steps[34]'(by decide +kernel)
theorem s63_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_34 :=
  LocalHeight.absolute pe context job63 s63_34 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(203408537726258027/1000000000000000000),(2016531851845607179/250000000000000000),(56213877131861657/500000000000000000)⟩ ⟨(9393/83200),0,(4163150754730581/4000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_35 := job63.block.steps[35]'(by decide +kernel)
theorem s63_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_35 :=
  LocalHeight.absolute pe context job63 s63_35 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(219196033111027523/1000000000000000000),(2016531851845607179/250000000000000000),(1211538022034967/10000000000000000)⟩ ⟨(9393/83200),0,(1080423203463794981/1000000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_36 := job63.block.steps[36]'(by decide +kernel)
theorem s63_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_36 :=
  LocalHeight.absolute pe context job63 s63_36 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(118104435213705131/500000000000000000),(2016531851845607179/250000000000000000),(65278559927173523/500000000000000000)⟩ ⟨(9393/83200),0,(224313625396640121/200000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_37 := job63.block.steps[37]'(by decide +kernel)
theorem s63_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_37 :=
  LocalHeight.absolute pe context job63 s63_37 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(25454215423840223/100000000000000000),(2016531851845607179/250000000000000000),(140690273310880769/1000000000000000000)⟩ ⟨(9393/83200),0,(582139970444811709/500000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_38 := job63.block.steps[38]'(by decide +kernel)
theorem s63_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_38 :=
  LocalHeight.absolute pe context job63 s63_38 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(137149185310205777/500000000000000000),(2016531851845607179/250000000000000000),(37902477142519613/250000000000000000)⟩ ⟨(9393/83200),0,(1208618315861118491/1000000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_39 := job63.block.steps[39]'(by decide +kernel)
theorem s63_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_39 :=
  LocalHeight.absolute pe context job63 s63_39 b063_9 (9393/83200) (1000315369787232321/1000000000000000000) ⟨(22579326923076923/200000000000000000),(53/40),(295587960077307381/1000000000000000000),(2016531851845607179/250000000000000000),(163377068191748827/1000000000000000000)⟩ ⟨(9393/83200),0,(1254645194968148843/1000000000000000000),(650193),(2)⟩
    b063_9_check rfl (b063_9_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_40 := job63.block.steps[40]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_10 : PairBlock :=
  ⟨.square (9289/83200) (22329326923076923/200000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(2379/3200), (2387/3200), (1000000000000000001/1000000000000000000), (21/50), (51977/1000000), (-25806287254276371/125000000000000000), (64102095751425457/500000000000000000), 0, 474, (51507282088705699/125000000000000000), 20, [((2379/6400), (-346573590279972143/500000000000000000))]⟩,
   (9289/83200), 700, (0)⟩

theorem b063_10_check : b063_10.check r 230 = true := by decide +kernel

theorem b063_10_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22329326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9289/83200):ℚ)*ℓ)) (Real.exp (((9289/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9289/83200) (2964/25) (53/40) (2425511346139349240972620569/200000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9289/83200) (2964/25) (53/40) (2425511346139349240972620569/200000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_40 :=
  LocalHeight.absolute pe context job63 s63_40 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(87594323873969/500000000000000),(8148283776245811129/1000000000000000000),(49405526221027057/500000000000000000)⟩ ⟨(9289/83200),0,(965825425002995089/1000000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_41 := job63.block.steps[41]'(by decide +kernel)
theorem s63_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_41 :=
  LocalHeight.absolute pe context job63 s63_41 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(9439293222812449/50000000000000000),(8148283776245811129/1000000000000000000),(26620060992685669/250000000000000000)⟩ ⟨(9289/83200),0,(62662888107210011/62500000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_42 := job63.block.steps[42]'(by decide +kernel)
theorem s63_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_42 :=
  LocalHeight.absolute pe context job63 s63_42 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(8137537009766137/40000000000000000),(8148283776245811129/1000000000000000000),(114744677602921637/1000000000000000000)⟩ ⟨(9289/83200),0,(4163150754730581/4000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_43 := job63.block.steps[43]'(by decide +kernel)
theorem s63_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_43 :=
  LocalHeight.absolute pe context job63 s63_43 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(43845648068012487/200000000000000000),(8148283776245811129/1000000000000000000),(123650552883933199/1000000000000000000)⟩ ⟨(9289/83200),0,(1080423203463794981/1000000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_44 := job63.block.steps[44]'(by decide +kernel)
theorem s63_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_44 :=
  LocalHeight.absolute pe context job63 s63_44 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(29530447176412531/125000000000000000),(8148283776245811129/1000000000000000000),(133247655123596421/1000000000000000000)⟩ ⟨(9289/83200),0,(224313625396640121/200000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_45 := job63.block.steps[45]'(by decide +kernel)
theorem s63_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_45 :=
  LocalHeight.absolute pe context job63 s63_45 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(127289777497452129/500000000000000000),(8148283776245811129/1000000000000000000),(14358963370428987/100000000000000000)⟩ ⟨(9289/83200),0,(582139970444811709/500000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_46 := job63.block.steps[46]'(by decide +kernel)
theorem s63_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_46 :=
  LocalHeight.absolute pe context job63 s63_46 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(17146167139119701/62500000000000000),(8148283776245811129/1000000000000000000),(154734301989836381/1000000000000000000)⟩ ⟨(9289/83200),0,(1208618315861118491/1000000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_47 := job63.block.steps[47]'(by decide +kernel)
theorem s63_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_47 :=
  LocalHeight.absolute pe context job63 s63_47 b063_10 (9289/83200) (1000315369787232321/1000000000000000000) ⟨(22329326923076923/200000000000000000),(53/40),(59126278367121271/200000000000000000),(8148283776245811129/1000000000000000000),(2605374382995781/15625000000000000)⟩ ⟨(9289/83200),0,(1254645194968148843/1000000000000000000),(560634),(2)⟩
    b063_10_check rfl (b063_10_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_48 := job63.block.steps[48]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_11 : PairBlock :=
  ⟨.square (1869/16640) (56159855769230769/500000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(2387/3200), (479/640), (1000000000000000001/1000000000000000000), (21/50), (5039/100000), (-4781707219974069/15625000000000000), (8531402406658023/62500000000000000), 0, 393, (237040402933166239/500000000000000000), 20, [((2387/6400), (-346573590279972143/500000000000000000))]⟩,
   (1869/16640), 700, (0)⟩

theorem b063_11_check : b063_11.check r 230 = true := by decide +kernel

theorem b063_11_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((56159855769230769/500000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1869/16640):ℚ)*ℓ)) (Real.exp (((1869/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1869/16640) (2964/25) (53/40) (11809216418003652279748235823/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1869/16640) (2964/25) (53/40) (11809216418003652279748235823/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_48 :=
  LocalHeight.absolute pe context job63 s63_48 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(439563228516984719/1000000000000000000),(4051919452855358179/500000000000000000),(122615106428469537/500000000000000000)⟩ ⟨(1869/16640),0,(19124236622418543/12500000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_49 := job63.block.steps[49]'(by decide +kernel)
theorem s63_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_49 :=
  LocalHeight.absolute pe context job63 s63_49 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(473679802575765937/1000000000000000000),(4051919452855358179/500000000000000000),(264263685576236761/1000000000000000000)⟩ ⟨(1869/16640),0,(1588202414004023719/1000000000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_50 := job63.block.steps[50]'(by decide +kernel)
theorem s63_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_50 :=
  LocalHeight.absolute pe context job63 s63_50 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(255222162378337843/500000000000000000),(4051919452855358179/500000000000000000),(17798402239255339/62500000000000000)⟩ ⟨(1869/16640),0,(1648684701544713977/1000000000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_51 := job63.block.steps[51]'(by decide +kernel)
theorem s63_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_51 :=
  LocalHeight.absolute pe context job63 s63_51 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(137515578698662483/250000000000000000),(4051919452855358179/500000000000000000),(76719280521243833/250000000000000000)⟩ ⟨(1869/16640),0,(1711470289391397517/1000000000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_52 := job63.block.steps[52]'(by decide +kernel)
theorem s63_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_52 :=
  LocalHeight.absolute pe context job63 s63_52 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(148188810944994011/250000000000000000),(4051919452855358179/500000000000000000),(165347651001946321/500000000000000000)⟩ ⟨(1869/16640),0,(888323446176537781/500000000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_53 := job63.block.steps[53]'(by decide +kernel)
theorem s63_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_53 :=
  LocalHeight.absolute pe context job63 s63_53 b063_11 (1869/16640) (1000315369787232321/1000000000000000000) ⟨(56159855769230769/500000000000000000),(53/40),(79845221527271097/125000000000000000),(4051919452855358179/500000000000000000),(89090530783493671/250000000000000000)⟩ ⟨(1869/16640),0,(1844305565614165473/1000000000000000000),(607206),(2)⟩
    b063_11_check rfl (b063_11_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_54 := job63.block.steps[54]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_12 : PairBlock :=
  ⟨.square (1837/16640) (22079326923076923/200000000000000000) (1179099569458203839/1000000000000000000) (1000315369787232321/1000000000000000000),
   ⟨(2387/3200), (479/640), (1000000000000000001/1000000000000000000), (21/50), (6419/125000), (-382692507530787/1562500000000000), (821314169176929/6250000000000000), 0, 440, (434877735001486917/1000000000000000000), 20, [((2387/6400), (-346573590279972143/500000000000000000))]⟩,
   (1837/16640), 700, (0)⟩

theorem b063_12_check : b063_12.check r 230 = true := by decide +kernel

theorem b063_12_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((22079326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1179099569458203839/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((1837/16640):ℚ)*ℓ)) (Real.exp (((1837/16640):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (1837/16640) (2964/25) (147387446182275479981297116821/125000000000000000000000000000) (6370851272574840006234294393/500000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (1837/16640) (2964/25) (147387446182275479981297116821/125000000000000000000000000000) (6370851272574840006234294393/500000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_54 :=
  LocalHeight.absolute pe context job63 s63_54 b063_12 (1837/16640) (1000315369787232321/1000000000000000000) ⟨(22079326923076923/200000000000000000),(1179099569458203839/1000000000000000000),(274385417921907889/1000000000000000000),(4157819980661637961/500000000000000000),(161206583176330757/1000000000000000000)⟩ ⟨(1837/16640),0,(1208618315861118491/1000000000000000000),(483412),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_55 := job63.block.steps[55]'(by decide +kernel)
theorem s63_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_55 :=
  LocalHeight.absolute pe context job63 s63_55 b063_12 (1837/16640) (1000315369787232321/1000000000000000000) ⟨(22079326923076923/200000000000000000),(1179099569458203839/1000000000000000000),(295681763530172739/1000000000000000000),(4157819980661637961/500000000000000000),(86859292974193339/500000000000000000)⟩ ⟨(1837/16640),0,(1254645194968148843/1000000000000000000),(483412),(2)⟩
    b063_12_check rfl (b063_12_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_56 := job63.block.steps[56]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_13 : PairBlock :=
  ⟨.square (9241/83200) (55534855769230769/500000000000000000) (53/40) (1000315369787232321/1000000000000000000),
   ⟨(479/640), (2403/3200), (1000000000000000001/1000000000000000000), (21/50), (9953/200000), (-86748099247271049/250000000000000000), (139916033082423683/1000000000000000000), 0, 365, (125782328935596341/250000000000000000), 20, [((479/1280), (-346573590279972143/500000000000000000))]⟩,
   (9241/83200), 700, (0)⟩

theorem b063_13_check : b063_13.check r 230 = true := by decide +kernel

theorem b063_13_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((55534855769230769/500000000000000000):ℚ):ℝ)*ℓ + (((53/40):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9241/83200):ℚ)*ℓ)) (Real.exp (((9241/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9241/83200) (2964/25) (53/40) (12407241312558743677116668931/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9241/83200) (2964/25) (53/40) (12407241312558743677116668931/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_56 :=
  LocalHeight.absolute pe context job63 s63_56 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(439632383688493081/1000000000000000000),(2046692307363215163/250000000000000000),(12515517287335633/50000000000000000)⟩ ⟨(9241/83200),0,(19124236622418543/12500000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_57 := job63.block.steps[57]'(by decide +kernel)
theorem s63_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_57 :=
  LocalHeight.absolute pe context job63 s63_57 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(4737543252060999/10000000000000000),(2046692307363215163/250000000000000000),(269738111524934211/1000000000000000000)⟩ ⟨(9241/83200),0,(1588202414004023719/1000000000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_58 := job63.block.steps[58]'(by decide +kernel)
theorem s63_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_58 :=
  LocalHeight.absolute pe context job63 s63_58 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(51052463143961437/100000000000000000),(2046692307363215163/250000000000000000),(9083554930578787/31250000000000000)⟩ ⟨(9241/83200),0,(1648684701544713977/1000000000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_59 := job63.block.steps[59]'(by decide +kernel)
theorem s63_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_59 :=
  LocalHeight.absolute pe context job63 s63_59 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(110029770891555857/200000000000000000),(2046692307363215163/250000000000000000),(313234318218603507/1000000000000000000)⟩ ⟨(9241/83200),0,(1711470289391397517/1000000000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_60 := job63.block.steps[60]'(by decide +kernel)
theorem s63_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_60 :=
  LocalHeight.absolute pe context job63 s63_60 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(59284850019426799/100000000000000000),(2046692307363215163/250000000000000000),(337545910094273571/1000000000000000000)⟩ ⟨(9241/83200),0,(888323446176537781/500000000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_61 := job63.block.steps[61]'(by decide +kernel)
theorem s63_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_61 :=
  LocalHeight.absolute pe context job63 s63_61 b063_13 (9241/83200) (1000315369787232321/1000000000000000000) ⟨(55534855769230769/500000000000000000),(53/40),(638862266702340639/1000000000000000000),(2046692307363215163/250000000000000000),(363744439208783013/1000000000000000000)⟩ ⟨(9241/83200),0,(1844305565614165473/1000000000000000000),(523569),(2)⟩
    b063_13_check rfl (b063_13_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_62 := job63.block.steps[62]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_14 : PairBlock :=
  ⟨.square (9081/83200) (21829326923076923/200000000000000000) (1171356611702532243/1000000000000000000) (1000315369787232321/1000000000000000000),
   ⟨(479/640), (2403/3200), (1000000000000000001/1000000000000000000), (21/50), (50727/1000000), (-71089556399102457/250000000000000000), (134696518799700819/1000000000000000000), 0, 409, (459555473257974829/1000000000000000000), 20, [((479/1280), (-346573590279972143/500000000000000000))]⟩,
   (9081/83200), 700, (0)⟩

theorem b063_14_check : b063_14.check r 230 = true := by decide +kernel

theorem b063_14_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((21829326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((1171356611702532243/1000000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((9081/83200):ℚ)*ℓ)) (Real.exp (((9081/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (9081/83200) (2964/25) (292839152925633060910703413713/250000000000000000000000000000) (13386949024788979696432195429/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (9081/83200) (2964/25) (292839152925633060910703413713/250000000000000000000000000000) (13386949024788979696432195429/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_62 :=
  LocalHeight.absolute pe context job63 s63_62 b063_14 (9081/83200) (1000315369787232321/1000000000000000000) ⟨(21829326923076923/200000000000000000),(1171356611702532243/1000000000000000000),(54887926488651293/200000000000000000),(8407559032583394513/1000000000000000000),(82410835900313009/500000000000000000)⟩ ⟨(9081/83200),0,(1208618315861118491/1000000000000000000),(416826),(2)⟩
    b063_14_check rfl (b063_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_63 := job63.block.steps[63]'(by decide +kernel)
theorem s63_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_63 :=
  LocalHeight.absolute pe context job63 s63_63 b063_14 (9081/83200) (1000315369787232321/1000000000000000000) ⟨(21829326923076923/200000000000000000),(1171356611702532243/1000000000000000000),(7393504647401621/25000000000000000),(8407559032583394513/1000000000000000000),(88807129320317443/500000000000000000)⟩ ⟨(9081/83200),0,(1254645194968148843/1000000000000000000),(416826),(2)⟩
    b063_14_check rfl (b063_14_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_64 := job63.block.steps[64]'(by decide +kernel)
/-- plan block 63 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b063_15 : PairBlock :=
  ⟨.square (20826926766666666666666703429/192498176000000000000000332800) (13524106565214069/125000000000000000) (582592918439936493/500000000000000000) (1000315369787232321/1000000000000000000),
   ⟨(2403/3200), (188211266047/250000000000), (1000000000000000001/1000000000000000000), (21/50), (201/4000), (-39389658532057587/125000000000000000), (68629886177352529/500000000000000000), 0, 386, (480880268590640499/1000000000000000000), 20, [((2403/6400), (-346573590279972143/500000000000000000))]⟩,
   (20826926766666666666666703429/192498176000000000000000332800), 700, (0)⟩

theorem b063_15_check : b063_15.check r 230 = true := by decide +kernel

theorem b063_15_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((13524106565214069/125000000000000000):ℚ):ℝ)*ℓ + (((582592918439936493/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((20826926766666666666666703429/192498176000000000000000332800):ℚ)*ℓ)) (Real.exp (((20826926766666666666666703429/192498176000000000000000332800):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (20826926766666666666666703429/192498176000000000000000332800) (2964/25) (291296459219968246627734860199/250000000000000000000000000000) (13901180260010584457421713267/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (20826926766666666666666703429/192498176000000000000000332800) (2964/25) (291296459219968246627734860199/250000000000000000000000000000) (13901180260010584457421713267/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s63_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_64 :=
  LocalHeight.absolute pe context job63 s63_64 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(10098444395608321/50000000000000000),(2119808003759016243/250000000000000000),(123373854562822103/1000000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(518371020185690997/500000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_65 := job63.block.steps[65]'(by decide +kernel)
theorem s63_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_65 :=
  LocalHeight.absolute pe context job63 s63_65 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(108822322644517291/500000000000000000),(2119808003759016243/250000000000000000),(66474740470779307/500000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(1076223487848331221/1000000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_66 := job63.block.steps[66]'(by decide +kernel)
theorem s63_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_66 :=
  LocalHeight.absolute pe context job63 s63_66 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(29317134010505317/125000000000000000),(2119808003759016243/250000000000000000),(71634158409265879/500000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(1117208476837223681/1000000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_67 := job63.block.steps[67]'(by decide +kernel)
theorem s63_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_67 :=
  LocalHeight.absolute pe context job63 s63_67 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(252740599745537461/1000000000000000000),(2119808003759016243/250000000000000000),(9649252886627403/62500000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(1159754265549766441/1000000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_68 := job63.block.steps[68]'(by decide +kernel)
theorem s63_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_68 :=
  LocalHeight.absolute pe context job63 s63_68 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(136178494495839017/500000000000000000),(2119808003759016243/250000000000000000),(166370830162912873/1000000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(601960146358989669/500000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_69 := job63.block.steps[69]'(by decide +kernel)
theorem s63_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_69 :=
  LocalHeight.absolute pe context job63 s63_69 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(14674794933480561/50000000000000000),(2119808003759016243/250000000000000000),(44820913621355029/250000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(78110516289579263/62500000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s63_70 := job63.block.steps[70]'(by decide +kernel)
theorem s63_70_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job63 s63_70 :=
  LocalHeight.absolute pe context job63 s63_70 b063_15 (20826926766666666666666703429/192498176000000000000000332800) (1000315369787232321/1000000000000000000) ⟨(13524106565214069/125000000000000000),(582592918439936493/500000000000000000),(59158193792202289/200000000000000000),(2119808003759016243/250000000000000000),(180685611347537433/1000000000000000000)⟩ ⟨(20826926766666666666666703429/192498176000000000000000332800),0,(1254645194968148843/1000000000000000000),(372258),(2)⟩
    b063_15_check rfl (b063_15_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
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
/-- plan block 69 (absolute), plan cells all; engine pair fee 0, Lean charge ≤ 0. -/
def b069_16 : PairBlock :=
  ⟨.square (7781/83200) (18704326923076923/200000000000000000) (517060564790178577/500000000000000000) (1000315369787232321/1000000000000000000),
   ⟨(389930136273/500000000000), (2503/3200), (1000000000000000001/1000000000000000000), (21/50), (21457/500000), (-217268470685835867/250000000000000000), (183422823561945289/1000000000000000000), 0, 162, (569054342810693487/500000000000000000), 20, [((389930136273/1000000000000), (-346573590279972143/500000000000000000))]⟩,
   (7781/83200), 700, (0)⟩

theorem b069_16_check : b069_16.check r 230 = true := by decide +kernel

theorem b069_16_gram (pe : LegendreInputs.PrimeEstimates) : ∀ ℓ : ℝ, ((ellLo r : ℚ) : ℝ) ≤ ℓ →
    (((18704326923076923/200000000000000000):ℚ):ℝ)*ℓ + (((517060564790178577/500000000000000000):ℚ):ℝ) ≤ gram (gramSupport (Real.exp (((7781/83200):ℚ)*ℓ)) (Real.exp (((7781/83200):ℚ)*ℓ))) := by
  intro ℓ hl
  have e1 : ellLo r = (2964/25) := by decide +kernel
  have hok : Q5.RestrictedCheck.FloorOK (7781/83200) (2964/25) (258530282395089288711764132421/250000000000000000000000000000) (24823239201636903762745289193/1000000000000000000000000000000) := by decide +kernel
  have h := Q5.RestrictedCheck.slab_full (7781/83200) (2964/25) (258530282395089288711764132421/250000000000000000000000000000) (24823239201636903762745289193/1000000000000000000000000000000) hok (by norm_num) (by norm_num) ℓ
    (by rw [← e1]; exact hl)
  exact gram_round_le h (by decide +kernel) (by decide +kernel) (le_trans (by rw [e1]; norm_num) hl)

theorem s69_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_0 :=
  LocalHeight.absolute pe context job69 s69_0 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(22075755581891977/125000000000000000),(4893893902903546499/500000000000000000),(35935598936361971/250000000000000000)⟩ ⟨(7781/83200),0,(965825425002995089/1000000000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_1 := job69.block.steps[1]'(by decide +kernel)
theorem s69_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_1 :=
  LocalHeight.absolute pe context job69 s69_1 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(47578318054588601/250000000000000000),(4893893902903546499/500000000000000000),(19362365076632103/125000000000000000)⟩ ⟨(7781/83200),0,(62662888107210011/62500000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_2 := job69.block.steps[2]'(by decide +kernel)
theorem s69_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_2 :=
  LocalHeight.absolute pe context job69 s69_2 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(5127109558053877/25000000000000000),(4893893902903546499/500000000000000000),(166921355962233053/1000000000000000000)⟩ ⟨(7781/83200),0,(4163150754730581/4000000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_3 := job69.block.steps[3]'(by decide +kernel)
theorem s69_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_3 :=
  LocalHeight.absolute pe context job69 s69_3 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(44200389581030509/200000000000000000),(4893893902903546499/500000000000000000),(35975381837388859/200000000000000000)⟩ ⟨(7781/83200),0,(1080423203463794981/1000000000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_4 := job69.block.steps[4]'(by decide +kernel)
theorem s69_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_4 :=
  LocalHeight.absolute pe context job69 s69_4 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(59538737695234311/250000000000000000),(4893893902903546499/500000000000000000),(4845950099094701/25000000000000000)⟩ ⟨(7781/83200),0,(224313625396640121/200000000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_5 := job69.block.steps[5]'(by decide +kernel)
theorem s69_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_5 :=
  LocalHeight.absolute pe context job69 s69_5 b069_16 (7781/83200) (1000315369787232321/1000000000000000000) ⟨(18704326923076923/200000000000000000),(517060564790178577/500000000000000000),(51327855812214129/200000000000000000),(4893893902903546499/500000000000000000),(1631895977439637/7812500000000000)⟩ ⟨(7781/83200),0,(582139970444811709/500000000000000000),(65376),(2)⟩
    b069_16_check rfl (b069_16_gram pe) rfl (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)
def s69_6 := job69.block.steps[6]'(by decide +kernel)
theorem s69_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_6 :=
  S8FlexTree.price_substep r job69 _ s69_6 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_7 := job69.block.steps[7]'(by decide +kernel)
theorem s69_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_7 :=
  S8FlexTree.price_substep r job69 _ s69_7 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_8 := job69.block.steps[8]'(by decide +kernel)
theorem s69_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_8 :=
  S8FlexTree.price_substep r job69 _ s69_8 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_9 := job69.block.steps[9]'(by decide +kernel)
theorem s69_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_9 :=
  S8FlexTree.price_substep r job69 _ s69_9 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_10 := job69.block.steps[10]'(by decide +kernel)
theorem s69_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_10 :=
  S8FlexTree.price_substep r job69 _ s69_10 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_11 := job69.block.steps[11]'(by decide +kernel)
theorem s69_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_11 :=
  S8FlexTree.price_substep r job69 _ s69_11 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K6End11PureD2.paid pe)
def s69_12 := job69.block.steps[12]'(by decide +kernel)
theorem s69_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_12 :=
  S8FlexTree.price_substep r job69 _ s69_12 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_13 := job69.block.steps[13]'(by decide +kernel)
theorem s69_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_13 :=
  S8FlexTree.price_substep r job69 _ s69_13 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_14 := job69.block.steps[14]'(by decide +kernel)
theorem s69_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_14 :=
  S8FlexTree.price_substep r job69 _ s69_14 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_15 := job69.block.steps[15]'(by decide +kernel)
theorem s69_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_15 :=
  S8FlexTree.price_substep r job69 _ s69_15 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_16 := job69.block.steps[16]'(by decide +kernel)
theorem s69_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_16 :=
  S8FlexTree.price_substep r job69 _ s69_16 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_17 := job69.block.steps[17]'(by decide +kernel)
theorem s69_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_17 :=
  S8FlexTree.price_substep r job69 _ s69_17 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K12End17PureD2.paid pe)
def s69_18 := job69.block.steps[18]'(by decide +kernel)
theorem s69_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_18 :=
  S8FlexTree.price_substep r job69 _ s69_18 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_19 := job69.block.steps[19]'(by decide +kernel)
theorem s69_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_19 :=
  S8FlexTree.price_substep r job69 _ s69_19 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_20 := job69.block.steps[20]'(by decide +kernel)
theorem s69_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_20 :=
  S8FlexTree.price_substep r job69 _ s69_20 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_21 := job69.block.steps[21]'(by decide +kernel)
theorem s69_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_21 :=
  S8FlexTree.price_substep r job69 _ s69_21 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_22 := job69.block.steps[22]'(by decide +kernel)
theorem s69_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_22 :=
  S8FlexTree.price_substep r job69 _ s69_22 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_23 := job69.block.steps[23]'(by decide +kernel)
theorem s69_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_23 :=
  S8FlexTree.price_substep r job69 _ s69_23 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K18End23PureD2.paid pe)
def s69_24 := job69.block.steps[24]'(by decide +kernel)
theorem s69_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_24 :=
  S8FlexTree.price_substep r job69 _ s69_24 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_25 := job69.block.steps[25]'(by decide +kernel)
theorem s69_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_25 :=
  S8FlexTree.price_substep r job69 _ s69_25 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_26 := job69.block.steps[26]'(by decide +kernel)
theorem s69_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_26 :=
  S8FlexTree.price_substep r job69 _ s69_26 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_27 := job69.block.steps[27]'(by decide +kernel)
theorem s69_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_27 :=
  S8FlexTree.price_substep r job69 _ s69_27 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_28 := job69.block.steps[28]'(by decide +kernel)
theorem s69_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_28 :=
  S8FlexTree.price_substep r job69 _ s69_28 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_29 := job69.block.steps[29]'(by decide +kernel)
theorem s69_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_29 :=
  S8FlexTree.price_substep r job69 _ s69_29 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K24End29PureD2.paid pe)
def s69_30 := job69.block.steps[30]'(by decide +kernel)
theorem s69_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_30 :=
  S8FlexTree.price_substep r job69 _ s69_30 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
def s69_31 := job69.block.steps[31]'(by decide +kernel)
theorem s69_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_31 :=
  S8FlexTree.price_substep r job69 _ s69_31 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
def s69_32 := job69.block.steps[32]'(by decide +kernel)
theorem s69_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_32 :=
  S8FlexTree.price_substep r job69 _ s69_32 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
def s69_33 := job69.block.steps[33]'(by decide +kernel)
theorem s69_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_33 :=
  S8FlexTree.price_substep r job69 _ s69_33 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
def s69_34 := job69.block.steps[34]'(by decide +kernel)
theorem s69_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_34 :=
  S8FlexTree.price_substep r job69 _ s69_34 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
def s69_35 := job69.block.steps[35]'(by decide +kernel)
theorem s69_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job69 s69_35 :=
  S8FlexTree.price_substep r job69 _ s69_35 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J69K30End35PureD2.paid pe)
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
  S8FlexTree.price_substep r job70 _ s70_0 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_1 := job70.block.steps[1]'(by decide +kernel)
theorem s70_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_1 :=
  S8FlexTree.price_substep r job70 _ s70_1 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_2 := job70.block.steps[2]'(by decide +kernel)
theorem s70_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_2 :=
  S8FlexTree.price_substep r job70 _ s70_2 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_3 := job70.block.steps[3]'(by decide +kernel)
theorem s70_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_3 :=
  S8FlexTree.price_substep r job70 _ s70_3 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_4 := job70.block.steps[4]'(by decide +kernel)
theorem s70_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_4 :=
  S8FlexTree.price_substep r job70 _ s70_4 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_5 := job70.block.steps[5]'(by decide +kernel)
theorem s70_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_5 :=
  S8FlexTree.price_substep r job70 _ s70_5 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K0End5PureD2.paid pe)
def s70_6 := job70.block.steps[6]'(by decide +kernel)
theorem s70_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_6 :=
  S8FlexTree.price_substep r job70 _ s70_6 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_7 := job70.block.steps[7]'(by decide +kernel)
theorem s70_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_7 :=
  S8FlexTree.price_substep r job70 _ s70_7 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_8 := job70.block.steps[8]'(by decide +kernel)
theorem s70_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_8 :=
  S8FlexTree.price_substep r job70 _ s70_8 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_9 := job70.block.steps[9]'(by decide +kernel)
theorem s70_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_9 :=
  S8FlexTree.price_substep r job70 _ s70_9 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_10 := job70.block.steps[10]'(by decide +kernel)
theorem s70_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_10 :=
  S8FlexTree.price_substep r job70 _ s70_10 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_11 := job70.block.steps[11]'(by decide +kernel)
theorem s70_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_11 :=
  S8FlexTree.price_substep r job70 _ s70_11 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K6End11PureD2.paid pe)
def s70_12 := job70.block.steps[12]'(by decide +kernel)
theorem s70_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_12 :=
  S8FlexTree.price_substep r job70 _ s70_12 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_13 := job70.block.steps[13]'(by decide +kernel)
theorem s70_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_13 :=
  S8FlexTree.price_substep r job70 _ s70_13 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_14 := job70.block.steps[14]'(by decide +kernel)
theorem s70_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_14 :=
  S8FlexTree.price_substep r job70 _ s70_14 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_15 := job70.block.steps[15]'(by decide +kernel)
theorem s70_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_15 :=
  S8FlexTree.price_substep r job70 _ s70_15 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_16 := job70.block.steps[16]'(by decide +kernel)
theorem s70_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_16 :=
  S8FlexTree.price_substep r job70 _ s70_16 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_17 := job70.block.steps[17]'(by decide +kernel)
theorem s70_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_17 :=
  S8FlexTree.price_substep r job70 _ s70_17 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K12End17PureD2.paid pe)
def s70_18 := job70.block.steps[18]'(by decide +kernel)
theorem s70_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_18 :=
  S8FlexTree.price_substep r job70 _ s70_18 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_19 := job70.block.steps[19]'(by decide +kernel)
theorem s70_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_19 :=
  S8FlexTree.price_substep r job70 _ s70_19 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_20 := job70.block.steps[20]'(by decide +kernel)
theorem s70_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_20 :=
  S8FlexTree.price_substep r job70 _ s70_20 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_21 := job70.block.steps[21]'(by decide +kernel)
theorem s70_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_21 :=
  S8FlexTree.price_substep r job70 _ s70_21 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_22 := job70.block.steps[22]'(by decide +kernel)
theorem s70_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_22 :=
  S8FlexTree.price_substep r job70 _ s70_22 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_23 := job70.block.steps[23]'(by decide +kernel)
theorem s70_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_23 :=
  S8FlexTree.price_substep r job70 _ s70_23 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K18End23PureD2.paid pe)
def s70_24 := job70.block.steps[24]'(by decide +kernel)
theorem s70_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_24 :=
  S8FlexTree.price_substep r job70 _ s70_24 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_25 := job70.block.steps[25]'(by decide +kernel)
theorem s70_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_25 :=
  S8FlexTree.price_substep r job70 _ s70_25 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_26 := job70.block.steps[26]'(by decide +kernel)
theorem s70_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_26 :=
  S8FlexTree.price_substep r job70 _ s70_26 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_27 := job70.block.steps[27]'(by decide +kernel)
theorem s70_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_27 :=
  S8FlexTree.price_substep r job70 _ s70_27 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_28 := job70.block.steps[28]'(by decide +kernel)
theorem s70_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_28 :=
  S8FlexTree.price_substep r job70 _ s70_28 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_29 := job70.block.steps[29]'(by decide +kernel)
theorem s70_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_29 :=
  S8FlexTree.price_substep r job70 _ s70_29 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K24End29PureD2.paid pe)
def s70_30 := job70.block.steps[30]'(by decide +kernel)
theorem s70_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_30 :=
  S8FlexTree.price_substep r job70 _ s70_30 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_31 := job70.block.steps[31]'(by decide +kernel)
theorem s70_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_31 :=
  S8FlexTree.price_substep r job70 _ s70_31 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_32 := job70.block.steps[32]'(by decide +kernel)
theorem s70_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_32 :=
  S8FlexTree.price_substep r job70 _ s70_32 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_33 := job70.block.steps[33]'(by decide +kernel)
theorem s70_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_33 :=
  S8FlexTree.price_substep r job70 _ s70_33 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_34 := job70.block.steps[34]'(by decide +kernel)
theorem s70_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_34 :=
  S8FlexTree.price_substep r job70 _ s70_34 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_35 := job70.block.steps[35]'(by decide +kernel)
theorem s70_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_35 :=
  S8FlexTree.price_substep r job70 _ s70_35 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K30End35PureD2.paid pe)
def s70_36 := job70.block.steps[36]'(by decide +kernel)
theorem s70_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_36 :=
  S8FlexTree.price_substep r job70 _ s70_36 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_37 := job70.block.steps[37]'(by decide +kernel)
theorem s70_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_37 :=
  S8FlexTree.price_substep r job70 _ s70_37 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_38 := job70.block.steps[38]'(by decide +kernel)
theorem s70_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_38 :=
  S8FlexTree.price_substep r job70 _ s70_38 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_39 := job70.block.steps[39]'(by decide +kernel)
theorem s70_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_39 :=
  S8FlexTree.price_substep r job70 _ s70_39 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_40 := job70.block.steps[40]'(by decide +kernel)
theorem s70_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_40 :=
  S8FlexTree.price_substep r job70 _ s70_40 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_41 := job70.block.steps[41]'(by decide +kernel)
theorem s70_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_41 :=
  S8FlexTree.price_substep r job70 _ s70_41 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K36End41PureD2.paid pe)
def s70_42 := job70.block.steps[42]'(by decide +kernel)
theorem s70_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_42 :=
  S8FlexTree.price_substep r job70 _ s70_42 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_43 := job70.block.steps[43]'(by decide +kernel)
theorem s70_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_43 :=
  S8FlexTree.price_substep r job70 _ s70_43 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_44 := job70.block.steps[44]'(by decide +kernel)
theorem s70_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_44 :=
  S8FlexTree.price_substep r job70 _ s70_44 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_45 := job70.block.steps[45]'(by decide +kernel)
theorem s70_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_45 :=
  S8FlexTree.price_substep r job70 _ s70_45 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_46 := job70.block.steps[46]'(by decide +kernel)
theorem s70_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_46 :=
  S8FlexTree.price_substep r job70 _ s70_46 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_47 := job70.block.steps[47]'(by decide +kernel)
theorem s70_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_47 :=
  S8FlexTree.price_substep r job70 _ s70_47 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K42End47PureD2.paid pe)
def s70_48 := job70.block.steps[48]'(by decide +kernel)
theorem s70_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_48 :=
  S8FlexTree.price_substep r job70 _ s70_48 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_49 := job70.block.steps[49]'(by decide +kernel)
theorem s70_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_49 :=
  S8FlexTree.price_substep r job70 _ s70_49 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_50 := job70.block.steps[50]'(by decide +kernel)
theorem s70_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_50 :=
  S8FlexTree.price_substep r job70 _ s70_50 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_51 := job70.block.steps[51]'(by decide +kernel)
theorem s70_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_51 :=
  S8FlexTree.price_substep r job70 _ s70_51 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_52 := job70.block.steps[52]'(by decide +kernel)
theorem s70_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_52 :=
  S8FlexTree.price_substep r job70 _ s70_52 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_53 := job70.block.steps[53]'(by decide +kernel)
theorem s70_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_53 :=
  S8FlexTree.price_substep r job70 _ s70_53 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K48End53PureD2.paid pe)
def s70_54 := job70.block.steps[54]'(by decide +kernel)
theorem s70_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_54 :=
  S8FlexTree.price_substep r job70 _ s70_54 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_55 := job70.block.steps[55]'(by decide +kernel)
theorem s70_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_55 :=
  S8FlexTree.price_substep r job70 _ s70_55 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_56 := job70.block.steps[56]'(by decide +kernel)
theorem s70_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_56 :=
  S8FlexTree.price_substep r job70 _ s70_56 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_57 := job70.block.steps[57]'(by decide +kernel)
theorem s70_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_57 :=
  S8FlexTree.price_substep r job70 _ s70_57 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_58 := job70.block.steps[58]'(by decide +kernel)
theorem s70_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_58 :=
  S8FlexTree.price_substep r job70 _ s70_58 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_59 := job70.block.steps[59]'(by decide +kernel)
theorem s70_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_59 :=
  S8FlexTree.price_substep r job70 _ s70_59 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K54End59PureD2.paid pe)
def s70_60 := job70.block.steps[60]'(by decide +kernel)
theorem s70_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_60 :=
  S8FlexTree.price_substep r job70 _ s70_60 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_61 := job70.block.steps[61]'(by decide +kernel)
theorem s70_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_61 :=
  S8FlexTree.price_substep r job70 _ s70_61 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_62 := job70.block.steps[62]'(by decide +kernel)
theorem s70_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_62 :=
  S8FlexTree.price_substep r job70 _ s70_62 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_63 := job70.block.steps[63]'(by decide +kernel)
theorem s70_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_63 :=
  S8FlexTree.price_substep r job70 _ s70_63 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_64 := job70.block.steps[64]'(by decide +kernel)
theorem s70_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_64 :=
  S8FlexTree.price_substep r job70 _ s70_64 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_65 := job70.block.steps[65]'(by decide +kernel)
theorem s70_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_65 :=
  S8FlexTree.price_substep r job70 _ s70_65 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K60End65PureD2.paid pe)
def s70_66 := job70.block.steps[66]'(by decide +kernel)
theorem s70_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_66 :=
  S8FlexTree.price_substep r job70 _ s70_66 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K66End69PureD2.paid pe)
def s70_67 := job70.block.steps[67]'(by decide +kernel)
theorem s70_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_67 :=
  S8FlexTree.price_substep r job70 _ s70_67 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K66End69PureD2.paid pe)
def s70_68 := job70.block.steps[68]'(by decide +kernel)
theorem s70_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_68 :=
  S8FlexTree.price_substep r job70 _ s70_68 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K66End69PureD2.paid pe)
def s70_69 := job70.block.steps[69]'(by decide +kernel)
theorem s70_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job70 s70_69 :=
  S8FlexTree.price_substep r job70 _ s70_69 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J70K66End69PureD2.paid pe)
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
  S8FlexTree.price_substep r job71 _ s71_0 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_1 := job71.block.steps[1]'(by decide +kernel)
theorem s71_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_1 :=
  S8FlexTree.price_substep r job71 _ s71_1 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_2 := job71.block.steps[2]'(by decide +kernel)
theorem s71_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_2 :=
  S8FlexTree.price_substep r job71 _ s71_2 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_3 := job71.block.steps[3]'(by decide +kernel)
theorem s71_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_3 :=
  S8FlexTree.price_substep r job71 _ s71_3 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_4 := job71.block.steps[4]'(by decide +kernel)
theorem s71_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_4 :=
  S8FlexTree.price_substep r job71 _ s71_4 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_5 := job71.block.steps[5]'(by decide +kernel)
theorem s71_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_5 :=
  S8FlexTree.price_substep r job71 _ s71_5 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K0End5PureD2.paid pe)
def s71_6 := job71.block.steps[6]'(by decide +kernel)
theorem s71_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_6 :=
  S8FlexTree.price_substep r job71 _ s71_6 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_7 := job71.block.steps[7]'(by decide +kernel)
theorem s71_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_7 :=
  S8FlexTree.price_substep r job71 _ s71_7 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_8 := job71.block.steps[8]'(by decide +kernel)
theorem s71_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_8 :=
  S8FlexTree.price_substep r job71 _ s71_8 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_9 := job71.block.steps[9]'(by decide +kernel)
theorem s71_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_9 :=
  S8FlexTree.price_substep r job71 _ s71_9 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_10 := job71.block.steps[10]'(by decide +kernel)
theorem s71_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_10 :=
  S8FlexTree.price_substep r job71 _ s71_10 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_11 := job71.block.steps[11]'(by decide +kernel)
theorem s71_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_11 :=
  S8FlexTree.price_substep r job71 _ s71_11 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K6End11PureD2.paid pe)
def s71_12 := job71.block.steps[12]'(by decide +kernel)
theorem s71_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_12 :=
  S8FlexTree.price_substep r job71 _ s71_12 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_13 := job71.block.steps[13]'(by decide +kernel)
theorem s71_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_13 :=
  S8FlexTree.price_substep r job71 _ s71_13 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_14 := job71.block.steps[14]'(by decide +kernel)
theorem s71_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_14 :=
  S8FlexTree.price_substep r job71 _ s71_14 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_15 := job71.block.steps[15]'(by decide +kernel)
theorem s71_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_15 :=
  S8FlexTree.price_substep r job71 _ s71_15 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_16 := job71.block.steps[16]'(by decide +kernel)
theorem s71_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_16 :=
  S8FlexTree.price_substep r job71 _ s71_16 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_17 := job71.block.steps[17]'(by decide +kernel)
theorem s71_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_17 :=
  S8FlexTree.price_substep r job71 _ s71_17 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K12End17PureD2.paid pe)
def s71_18 := job71.block.steps[18]'(by decide +kernel)
theorem s71_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_18 :=
  S8FlexTree.price_substep r job71 _ s71_18 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_19 := job71.block.steps[19]'(by decide +kernel)
theorem s71_19_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_19 :=
  S8FlexTree.price_substep r job71 _ s71_19 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_20 := job71.block.steps[20]'(by decide +kernel)
theorem s71_20_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_20 :=
  S8FlexTree.price_substep r job71 _ s71_20 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_21 := job71.block.steps[21]'(by decide +kernel)
theorem s71_21_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_21 :=
  S8FlexTree.price_substep r job71 _ s71_21 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_22 := job71.block.steps[22]'(by decide +kernel)
theorem s71_22_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_22 :=
  S8FlexTree.price_substep r job71 _ s71_22 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_23 := job71.block.steps[23]'(by decide +kernel)
theorem s71_23_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_23 :=
  S8FlexTree.price_substep r job71 _ s71_23 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K18End23PureD2.paid pe)
def s71_24 := job71.block.steps[24]'(by decide +kernel)
theorem s71_24_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_24 :=
  S8FlexTree.price_substep r job71 _ s71_24 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_25 := job71.block.steps[25]'(by decide +kernel)
theorem s71_25_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_25 :=
  S8FlexTree.price_substep r job71 _ s71_25 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_26 := job71.block.steps[26]'(by decide +kernel)
theorem s71_26_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_26 :=
  S8FlexTree.price_substep r job71 _ s71_26 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_27 := job71.block.steps[27]'(by decide +kernel)
theorem s71_27_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_27 :=
  S8FlexTree.price_substep r job71 _ s71_27 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_28 := job71.block.steps[28]'(by decide +kernel)
theorem s71_28_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_28 :=
  S8FlexTree.price_substep r job71 _ s71_28 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_29 := job71.block.steps[29]'(by decide +kernel)
theorem s71_29_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_29 :=
  S8FlexTree.price_substep r job71 _ s71_29 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K24End29PureD2.paid pe)
def s71_30 := job71.block.steps[30]'(by decide +kernel)
theorem s71_30_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_30 :=
  S8FlexTree.price_substep r job71 _ s71_30 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_31 := job71.block.steps[31]'(by decide +kernel)
theorem s71_31_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_31 :=
  S8FlexTree.price_substep r job71 _ s71_31 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_32 := job71.block.steps[32]'(by decide +kernel)
theorem s71_32_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_32 :=
  S8FlexTree.price_substep r job71 _ s71_32 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_33 := job71.block.steps[33]'(by decide +kernel)
theorem s71_33_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_33 :=
  S8FlexTree.price_substep r job71 _ s71_33 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_34 := job71.block.steps[34]'(by decide +kernel)
theorem s71_34_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_34 :=
  S8FlexTree.price_substep r job71 _ s71_34 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_35 := job71.block.steps[35]'(by decide +kernel)
theorem s71_35_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_35 :=
  S8FlexTree.price_substep r job71 _ s71_35 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K30End35PureD2.paid pe)
def s71_36 := job71.block.steps[36]'(by decide +kernel)
theorem s71_36_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_36 :=
  S8FlexTree.price_substep r job71 _ s71_36 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_37 := job71.block.steps[37]'(by decide +kernel)
theorem s71_37_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_37 :=
  S8FlexTree.price_substep r job71 _ s71_37 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_38 := job71.block.steps[38]'(by decide +kernel)
theorem s71_38_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_38 :=
  S8FlexTree.price_substep r job71 _ s71_38 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_39 := job71.block.steps[39]'(by decide +kernel)
theorem s71_39_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_39 :=
  S8FlexTree.price_substep r job71 _ s71_39 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_40 := job71.block.steps[40]'(by decide +kernel)
theorem s71_40_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_40 :=
  S8FlexTree.price_substep r job71 _ s71_40 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_41 := job71.block.steps[41]'(by decide +kernel)
theorem s71_41_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_41 :=
  S8FlexTree.price_substep r job71 _ s71_41 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K36End41PureD2.paid pe)
def s71_42 := job71.block.steps[42]'(by decide +kernel)
theorem s71_42_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_42 :=
  S8FlexTree.price_substep r job71 _ s71_42 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_43 := job71.block.steps[43]'(by decide +kernel)
theorem s71_43_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_43 :=
  S8FlexTree.price_substep r job71 _ s71_43 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_44 := job71.block.steps[44]'(by decide +kernel)
theorem s71_44_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_44 :=
  S8FlexTree.price_substep r job71 _ s71_44 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_45 := job71.block.steps[45]'(by decide +kernel)
theorem s71_45_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_45 :=
  S8FlexTree.price_substep r job71 _ s71_45 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_46 := job71.block.steps[46]'(by decide +kernel)
theorem s71_46_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_46 :=
  S8FlexTree.price_substep r job71 _ s71_46 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_47 := job71.block.steps[47]'(by decide +kernel)
theorem s71_47_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_47 :=
  S8FlexTree.price_substep r job71 _ s71_47 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K42End47PureD2.paid pe)
def s71_48 := job71.block.steps[48]'(by decide +kernel)
theorem s71_48_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_48 :=
  S8FlexTree.price_substep r job71 _ s71_48 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_49 := job71.block.steps[49]'(by decide +kernel)
theorem s71_49_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_49 :=
  S8FlexTree.price_substep r job71 _ s71_49 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_50 := job71.block.steps[50]'(by decide +kernel)
theorem s71_50_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_50 :=
  S8FlexTree.price_substep r job71 _ s71_50 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_51 := job71.block.steps[51]'(by decide +kernel)
theorem s71_51_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_51 :=
  S8FlexTree.price_substep r job71 _ s71_51 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_52 := job71.block.steps[52]'(by decide +kernel)
theorem s71_52_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_52 :=
  S8FlexTree.price_substep r job71 _ s71_52 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_53 := job71.block.steps[53]'(by decide +kernel)
theorem s71_53_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_53 :=
  S8FlexTree.price_substep r job71 _ s71_53 context.adm context.deg (by decide +kernel) (SimplifiedKeptCoupon228J71K48End53PureD2.paid pe)
def s71_54 := job71.block.steps[54]'(by decide +kernel)
theorem s71_54_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_54 :=
  pointPaid context.row job71 s71_54 ⟨(2749/41600),(3/16),(727495707309100677/1000000000000000000),(3047),(1)⟩ ⟨(2749/41600),(563/400),(119391075341345311/1000000000000000000),(3211298615865855787/250000000000000000),(167169490122729789/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_55 := job71.block.steps[55]'(by decide +kernel)
theorem s71_55_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_55 :=
  pointPaid context.row job71 s71_55 ⟨(1097/16640),(3/16),(727495707309100677/1000000000000000000),(2991),(1)⟩ ⟨(1097/16640),(563/400),(14972466418776283/125000000000000000),(3217756852194383723/250000000000000000),(168388038809186799/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_56 := job71.block.steps[56]'(by decide +kernel)
theorem s71_56_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_56 :=
  pointPaid context.row job71 s71_56 ⟨(171/2600),(1/4),(412180317675032041/500000000000000000),(3126),(1)⟩ ⟨(171/2600),(147/100),(152628464593554653/1000000000000000000),(1281062553556126821/100000000000000000),(42507165789651329/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_57 := job71.block.steps[57]'(by decide +kernel)
theorem s71_57_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_57 :=
  pointPaid context.row job71 s71_57 ⟨(5459/83200),(1/4),(412180317675032041/500000000000000000),(3068),(1)⟩ ⟨(5459/83200),(147/100),(76559435677741757/500000000000000000),(200567491967238407/15625000000000000),(107036845387771647/500000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_58 := job71.block.steps[58]'(by decide +kernel)
theorem s71_58_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_58 :=
  pointPaid context.row job71 s71_58 ⟨(2723/41600),(1/4),(412180317675032041/500000000000000000),(3012),(1)⟩ ⟨(2723/41600),(147/100),(38402709212416103/250000000000000000),(12862116710804016723/1000000000000000000),(43124877278736683/200000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_59 := job71.block.steps[59]'(by decide +kernel)
theorem s71_59_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_59 :=
  pointPaid context.row job71 s71_59 ⟨(5433/83200),(5/16),(233530744679027803/250000000000000000),(3148),(1)⟩ ⟨(5433/83200),(613/400),(195746225619193181/1000000000000000000),(12801798245907451883/1000000000000000000),(272170608303275021/1000000000000000000)⟩ (by decide +kernel) rfl context.geometry
def s71_60 := job71.block.steps[60]'(by decide +kernel)
def caps71_60 : List (ℕ×ℕ) := [(6974080,721259),(6998272,724276),(7022592,726005),(7030912,726005),(7049216,727528),(7054208,728230),(7078912,731461),(7080064,731638),(7091072,733033),(7107456,735057),(7110272,735320),(7115136,736023),(7135872,738013),(7139968,738013),(7143296,738013),(7153280,738013),(7166336,739381),(7166464,739387),(7176064,740712),(7178240,741006),(7195520,743234),(7198720,743646),(7200640,743896),(7212160,745371),(7215488,745819),(7225856,747065),(7226880,747200),(7233664,748033),(7235712,748205),(7255296,749831),(7255808,749831),(7258368,749831),(7259520,749831),(7270784,749831),(7272704,749831),(7275520,750041),(7284096,751329),(7284224,751345),(7292288,752448),(7295488,752873),(7308544,754602),(7310336,754821),(7313920,755287),(7317632,755714),(7327232,756966),(7332224,757565),(7336064,758024),(7337600,758232),(7338880,758355),(7343744,759018),(7349888,759701),(7362560,761302),(7363840,761466),(7365888,761638),(7370752,762064),(7377408,762064),(7389184,762064),(7392512,762064),(7394048,762064),(7396736,762280),(7400192,762822),(7412352,764537),(7413120,764644),(7414528,764833),(7415168,764920),(7428864,766697),(7432320,767130),(7438464,767947),(7443584,768592),(7450112,769422),(7453440,769828),(7455872,770099),(7463296,770978),(7464064,771116),(7465472,771251),(7474048,772376),(7475456,772534),(7491968,773900),(7492224,773900),(7498368,773900),(7498880,773900),(7504128,773900),(7510272,773900),(7516800,774624),(7518336,774840),(7521536,775308),(7526912,776058),(7532160,776765),(7534976,777130),(7539328,777710),(7549952,779052),(7550720,779197),(7555456,779783),(7556736,779964),(7576448,782424),(7578240,782642),(7580160,782814),(7580800,782952),(7581952,783087),(7591040,784212),(7596544,784845),(7596672,784845),(7603584,785707),(7607552,786262),(7613312,786349),(7615104,786349),(7618176,786349),(7629824,786349),(7631232,786349),(7639040,786902),(7640576,787134),(7644672,787717),(7649920,788441),(7650176,788480),(7655296,789169),(7655680,789214),(7657088,789438),(7662208,790100),(7667712,790829),(7669376,791051),(7671040,791272),(7683200,792775),(7686912,793276),(7687040,793276),(7688704,793484),(7702656,795226),(7703424,795263),(7707904,795803),(7710336,796081),(7712768,796455),(7713152,796509),(7720960,797461),(7721984,797642),(7722112,797642),(7732608,798901),(7736192,799268),(7740288,799769),(7741440,799863),(7744768,800289),(7752320,801154),(7758336,801263),(7762560,801263),(7768704,801263),(7770240,801263),(7773312,801263),(7778560,801263),(7783168,801307),(7785472,801691),(7786240,801810),(7786880,801908),(7799936,803736),(7801216,803922),(7805568,804493),(7808000,804816),(7812480,805430),(7816576,805965),(7826304,807146),(7832960,807985),(7834496,808190),(7837184,808510),(7841152,809069),(7848192,809920),(7849984,810177),(7853184,810578),(7857920,811133),(7863168,811733),(7867136,812208),(7869952,812556),(7871360,812734),(7877504,813447),(7885184,813547),(7885696,813547),(7890944,813547),(7891584,813547),(7901184,813547),(7901824,813547),(7902592,813547),(7904640,813547),(7911552,814600),(7911808,814636),(7913472,814870),(7919360,815705),(7920128,815805),(7921024,815910),(7921152,815947),(7931520,817298),(7934208,817646),(7938176,818180),(7941120,818537),(7941504,818613),(7944064,818922),(7950208,819701),(7956096,820474),(7961984,821227),(7963008,821353),(7965952,821702),(7966976,821821),(7969152,822071),(7981056,823567),(7983872,823859),(7984000,823859),(7987712,824331),(7990528,824659),(7996928,825551),(8004352,826290),(8009216,826857),(8014336,827487),(8021376,828352),(8026240,829034),(8031872,829750),(8034944,830002),(8047872,831317),(8050816,831317),(8054400,831317),(8055808,831317),(8064384,831317),(8070912,831317),(8071808,831317),(8091008,832906),(8094336,833351),(8097792,833820),(8114304,836019),(8124416,837290),(8125696,837471),(8139392,839123),(8155008,841045),(8163072,842101),(8185728,844831),(8191104,845455),(8193664,845678),(8220672,849024),(8254208,850108),(8263552,850108)]
def refss71_60 : List (ℕ×ℕ) := [(312,612),(335,612),(613,624),(613,624),(206,613),(231,613),(291,613),(293,613),(308,613),(325,613),(327,613),(331,613),(614,624),(614,624),(614,624),(614,624),(199,614),(199,614),(244,614),(251,614),(288,614),(293,614),(296,614),(311,614),(315,614),(325,614),(326,614),(332,614),(333,614),(615,624),(615,624),(615,624),(615,624),(615,624),(615,624),(99,615),(205,615),(205,615),(242,615),(252,615),(282,615),(285,615),(291,615),(296,615),(309,615),(314,615),(318,615),(320,615),(321,615),(326,615),(331,615),(341,615),(342,615),(343,615),(616,624),(616,624),(616,624),(616,624),(616,624),(100,616),(161,616),(238,616),(241,616),(245,616),(247,616),(280,616),(286,616),(296,616),(303,616),(311,616),(314,616),(317,616),(324,616),(325,616),(326,616),(334,616),(335,616),(617,624),(617,624),(617,624),(617,624),(617,624),(617,624),(158,617),(175,617),(201,617),(229,617),(248,617),(256,617),(267,617),(287,617),(289,617),(296,617),(298,617),(321,617),(322,617),(324,617),(325,617),(326,617),(334,617),(338,617),(338,617),(343,617),(346,617),(618,624),(618,624),(618,624),(618,624),(618,624),(140,618),(163,618),(199,618),(227,618),(228,618),(247,618),(248,618),(253,618),(266,618),(277,618),(281,618),(284,618),(302,618),(307,618),(307,618),(309,618),(323,618),(324,618),(328,618),(330,618),(332,618),(333,618),(339,618),(340,618),(340,618),(347,618),(349,618),(351,618),(352,618),(354,618),(358,618),(619,624),(619,624),(619,624),(619,624),(619,624),(619,624),(29,619),(125,619),(140,619),(151,619),(238,619),(243,619),(256,619),(262,619),(273,619),(281,619),(296,619),(305,619),(307,619),(310,619),(315,619),(322,619),(324,619),(327,619),(331,619),(335,619),(338,619),(340,619),(341,619),(345,619),(620,624),(620,624),(620,624),(620,624),(620,624),(620,624),(620,624),(620,624),(182,620),(184,620),(197,620),(229,620),(232,620),(235,620),(236,620),(266,620),(272,620),(280,620),(285,620),(286,620),(290,620),(299,620),(307,620),(314,620),(315,620),(318,620),(319,620),(321,620),(332,620),(334,620),(334,620),(337,620),(339,620),(344,620),(348,620),(351,620),(354,620),(358,620),(361,620),(364,620),(365,620),(621,624),(621,624),(621,624),(621,624),(621,624),(621,624),(621,624),(209,621),(225,621),(239,621),(281,621),(297,621),(299,621),(315,621),(330,621),(337,621),(352,621),(355,621),(356,621),(370,621),(622,624),(622,624)]
theorem s71_60_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_60 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_60 refss71_60 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_60 rfl (by decide +kernel) (by decide +kernel)
def s71_61 := job71.block.steps[61]'(by decide +kernel)
def caps71_61 : List (ℕ×ℕ) := [(6717824,694680),(6738816,697375),(6760320,700044),(6775808,701919),(6784384,701970),(6796288,701970),(6809728,703261),(6818560,704473),(6831616,706202),(6837632,706960),(6842496,707603),(6853120,708943),(6865024,710371),(6866304,710627),(6873216,711424),(6888448,713263),(6891904,713777),(6894080,713806),(6895232,713806),(6906112,713806),(6916864,713806),(6917248,713806),(6923392,714662),(6923648,714691),(6940160,716985),(6945152,717616),(6946048,717728),(6946304,717792),(6958080,719268),(6964480,720139),(6966144,720334),(6967168,720430),(6977152,721725),(6983808,722463),(6990848,723402),(6993152,723676),(6994048,723826),(7004928,725099),(7005056,725099),(7009792,725613),(7010816,725810),(7016576,726005),(7022720,726005),(7023104,726005),(7025664,726005),(7042816,726603),(7044352,726826),(7044864,726903),(7049600,727571),(7054592,728263),(7064704,729622),(7065728,729756),(7070464,730360),(7074048,730850),(7076480,731149),(7085312,732254),(7087616,732533),(7088512,732629),(7104384,734662),(7105792,734784),(7105920,734784),(7113088,735733),(7124608,737117),(7125376,737231),(7127936,737476),(7130496,737812),(7134080,738013),(7139200,738013),(7139840,738013),(7142912,738013),(7150592,738013),(7162752,738860),(7165952,739320),(7167104,739485),(7174784,740516),(7175808,740672),(7184128,741764),(7184512,741823),(7191168,742715),(7196544,743388),(7199360,743730),(7200512,743896),(7202176,744077),(7206400,744637),(7220992,746414),(7227648,747274),(7227904,747328),(7230592,747609),(7235840,748325),(7241344,748958),(7244288,749306),(7252352,749831),(7255936,749831),(7257728,749831),(7261056,749831),(7262336,749831),(7263616,749831),(7279616,750681),(7282048,751037),(7285632,751543),(7288192,751890),(7296640,753010),(7299712,753416),(7305728,754186),(7308544,754602),(7309568,754704),(7314048,755287),(7319296,755985),(7319552,755985),(7321856,756257),(7332096,757511),(7337088,758173),(7337216,758232),(7338240,758355),(7350528,759851),(7352448,759991),(7356160,760458),(7358464,760776),(7366016,761638),(7367168,761835),(7370624,762064),(7376256,762064),(7382144,762064),(7382400,762064),(7384064,762064),(7390080,762064),(7397376,762416),(7399040,762654),(7406464,763734),(7410560,764289),(7411840,764464),(7413504,764681),(7426944,766447),(7430144,766835),(7431424,767054),(7431552,767054),(7431808,767054),(7438976,768021),(7440640,768218),(7441536,768313),(7448448,769199),(7453824,769870),(7454976,769983),(7458304,770436),(7468160,771660),(7470464,771934),(7473536,772224),(7476864,772691),(7485056,773699),(7487104,773871),(7498752,773900),(7500288,773900),(7500416,773900),(7502208,773900),(7506304,773900),(7509632,773900),(7513088,774029),(7516544,774579),(7522432,775423),(7526400,775992),(7528192,776230),(7535872,777251),(7538432,777596),(7547264,778745),(7553280,779533),(7554176,779617),(7555840,779841),(7556480,779873),(7558272,780149),(7566080,781147),(7567360,781258),(7574016,782055),(7579136,782679),(7579776,782814),(7584896,783496),(7590272,784060),(7592192,784370),(7600256,785371),(7603712,785707),(7603968,785707),(7608448,786262),(7613440,786349),(7615104,786349),(7618560,786349),(7623040,786349),(7623552,786349),(7627008,786349),(7630336,786349),(7631232,786349),(7634688,786349),(7635328,786349),(7647232,788091),(7650176,788480),(7656832,789391),(7657344,789438),(7664128,790335),(7665664,790520),(7667712,790829),(7669888,791119),(7679744,792322),(7680512,792413),(7687168,793276),(7693696,794139),(7695232,794268),(7696768,794504),(7699072,794750),(7707776,795803),(7708800,795945),(7718656,797133),(7722880,797642),(7724032,797820),(7732352,798877),(7739008,799659),(7739136,799659),(7753728,801263),(7756800,801263),(7758848,801263),(7760768,801263),(7761536,801263),(7775104,801263),(7783296,801328),(7785344,801669),(7793792,802905),(7810304,805129),(7815296,805753),(7826688,807236),(7835264,808291),(7836160,808398),(7858048,811133),(7861120,811423),(7882112,813547),(7889024,813547),(7893248,813547),(7905152,813607),(7929344,817021),(7955200,820382),(7960448,821000)]
def refss71_61 : List (ℕ×ℕ) := [(274,610),(307,610),(329,610),(341,610),(611,624),(611,624),(195,611),(239,611),(274,611),(285,611),(293,611),(307,611),(320,611),(322,611),(328,611),(340,611),(343,611),(612,624),(612,624),(612,624),(612,624),(612,624),(168,612),(171,612),(255,612),(267,612),(269,612),(270,612),(291,612),(301,612),(303,612),(304,612),(316,612),(322,612),(329,612),(331,612),(332,612),(340,612),(340,612),(343,612),(344,612),(613,624),(613,624),(613,624),(613,624),(145,613),(166,613),(172,613),(208,613),(232,613),(263,613),(266,613),(276,613),(283,613),(287,613),(300,613),(303,613),(304,613),(322,613),(323,613),(323,613),(330,613),(339,613),(339,613),(341,613),(343,613),(614,624),(614,624),(614,624),(614,624),(614,624),(167,614),(196,614),(204,614),(239,614),(243,614),(266,614),(267,614),(281,614),(290,614),(294,614),(296,614),(298,614),(304,614),(320,614),(326,614),(327,614),(329,614),(334,614),(338,614),(340,614),(615,624),(615,624),(615,624),(615,624),(615,624),(615,624),(168,615),(190,615),(213,615),(226,615),(255,615),(263,615),(276,615),(282,615),(283,615),(291,615),(299,615),(299,615),(302,615),(314,615),(319,615),(320,615),(321,615),(332,615),(333,615),(336,615),(338,615),(343,615),(344,615),(616,624),(616,624),(616,624),(616,624),(616,624),(616,624),(113,616),(145,616),(212,616),(231,616),(236,616),(242,616),(276,616),(282,616),(285,616),(285,616),(285,616),(296,616),(299,616),(300,616),(309,616),(315,616),(316,616),(319,616),(329,616),(331,616),(333,616),(336,616),(342,616),(343,616),(617,624),(617,624),(617,624),(617,624),(617,624),(617,624),(71,617),(154,617),(206,617),(227,617),(234,617),(258,617),(265,617),(283,617),(293,617),(294,617),(296,617),(297,617),(300,617),(310,617),(311,617),(318,617),(323,617),(324,617),(329,617),(333,617),(335,617),(341,617),(343,617),(343,617),(346,617),(618,624),(618,624),(618,624),(618,624),(618,624),(618,624),(618,624),(618,624),(618,624),(618,624),(214,618),(228,618),(252,618),(253,618),(270,618),(273,618),(277,618),(281,618),(297,618),(298,618),(307,618),(314,618),(316,618),(318,618),(320,618),(328,618),(329,618),(337,618),(340,618),(341,618),(346,618),(351,618),(351,618),(619,624),(619,624),(619,624),(619,624),(619,624),(619,624),(46,619),(122,619),(211,619),(268,619),(278,619),(297,619),(308,619),(309,619),(331,619),(333,619),(620,624),(620,624),(620,624),(41,620),(261,620),(306,620),(312,620)]
theorem s71_61_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_61 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_61 refss71_61 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_61 rfl (by decide +kernel) (by decide +kernel)
def s71_62 := job71.block.steps[62]'(by decide +kernel)
def caps71_62 : List (ℕ×ℕ) := [(6473344,669336),(6493696,672067),(6514688,674745),(6526976,676241),(6537600,677587),(6547968,678829),(6562432,679292),(6569088,679292),(6582400,680154),(6587008,680815),(6590464,681286),(6602368,682877),(6613504,684358),(6622720,685541),(6639488,687566),(6639616,687566),(6643072,688071),(6646144,688479),(6658816,689919),(6666112,690448),(6668800,690448),(6674432,690448),(6678528,690448),(6693376,691388),(6693504,691403),(6694912,691605),(6700416,692384),(6706560,693226),(6710144,693678),(6716800,694547),(6720128,695004),(6722048,695219),(6727296,695904),(6739840,697476),(6742656,697842),(6742784,697901),(6747136,698367),(6749568,698722),(6753024,699105),(6755712,699500),(6765952,700760),(6766208,700760),(6767744,700918),(6771328,701393),(6783872,701970),(6785536,701970),(6788864,701970),(6791424,701970),(6801536,702007),(6802816,702226),(6805760,702693),(6811136,703468),(6812928,703715),(6818560,704473),(6822144,704963),(6823296,705103),(6832384,706325),(6836480,706815),(6839680,707267),(6845056,707943),(6847744,708303),(6857472,709513),(6861312,710005),(6861440,710005),(6864768,710371),(6866304,710627),(6870784,711157),(6874240,711566),(6874368,711566),(6875904,711698),(6888064,713263),(6889472,713441),(6889984,713441),(6893312,713806),(6905344,713806),(6906112,713806),(6911232,713806),(6914176,713806),(6916864,713806),(6920832,714271),(6929024,715476),(6929792,715579),(6931456,715800),(6935296,716309),(6937984,716671),(6944512,717557),(6945024,717616),(6954880,718872),(6958336,719345),(6961152,719689),(6962304,719870),(6976768,721612),(6976896,721612),(6977920,721783),(6979072,721961),(6979328,721961),(6987904,722993),(6990720,723402),(6990976,723402),(6996096,723966),(7001088,724590),(7005184,725099),(7014400,726005),(7020416,726005),(7021056,726005),(7023872,726005),(7032192,726005),(7035776,726005),(7036288,726005),(7037312,726005),(7047168,727232),(7048960,727499),(7049728,727594),(7054592,728263),(7057792,728704),(7062272,729277),(7065728,729756),(7073792,730776),(7077376,731230),(7083136,731978),(7083264,731978),(7094144,733363),(7094400,733393),(7099776,734040),(7106944,734919),(7107072,734919),(7108224,735069),(7109248,735192),(7116672,736165),(7118848,736475),(7123712,736950),(7136128,738013),(7138816,738013),(7139584,738013),(7139968,738013),(7154816,738013),(7155712,738013),(7159424,738365),(7164928,739170),(7167232,739497),(7168256,739644),(7173504,740376),(7181056,741385),(7182464,741548),(7191936,742784),(7192576,742858),(7196032,743310),(7197312,743469),(7204224,744346),(7212160,745371),(7214080,745576),(7215104,745693),(7220224,746303),(7227904,747328),(7228032,747328),(7229184,747467),(7231360,747741),(7234048,748033),(7241856,748958),(7250048,749831),(7250560,749831),(7255936,749831),(7256320,749831),(7256448,749831),(7269760,749831),(7271424,749831),(7274496,749867),(7278464,750510),(7281024,750884),(7283456,751239),(7285888,751576),(7286784,751685),(7289344,752056),(7290240,752161),(7299584,753416),(7304064,753998),(7304576,754063),(7310592,754821),(7311744,754975),(7311872,754975),(7322240,756359),(7325824,756758),(7329152,757189),(7331712,757511),(7333888,757750),(7337984,758232),(7338368,758355),(7339136,758465),(7341568,758745),(7349248,759701),(7350016,759701),(7351168,759851),(7352192,759991),(7354368,760301),(7355904,760458),(7358592,760776),(7366144,761638),(7370496,762064),(7376000,762064),(7376256,762064),(7382912,762064),(7383808,762064),(7396864,762301),(7396992,762325),(7399936,762788),(7402368,763143),(7410560,764289),(7412352,764537),(7413632,764691),(7416960,765153),(7418496,765336),(7424256,766110),(7428864,766697),(7434112,767361),(7438464,767947),(7441536,768313),(7453824,769870),(7454336,769870),(7456768,770219),(7466752,771443),(7470848,771934),(7474816,772376),(7476480,772691),(7486848,773871),(7491712,773900),(7494784,773900),(7503616,773900),(7516416,774559),(7516928,774634),(7521408,775290),(7539968,777766),(7540992,777940),(7542272,778067),(7565696,781035),(7569536,781580),(7586688,783628),(7596160,784845),(7603840,785707),(7610112,786349),(7636864,786549),(7660800,789916),(7668352,790905)]
def refss71_62 : List (ℕ×ℕ) := [(210,608),(275,608),(308,608),(321,608),(331,608),(339,608),(609,624),(609,624),(169,609),(206,609),(224,609),(263,609),(286,609),(300,609),(319,609),(319,609),(323,609),(326,609),(336,609),(610,624),(610,624),(610,624),(610,624),(175,610),(176,610),(188,610),(222,610),(246,610),(256,610),(272,610),(279,610),(282,610),(291,610),(308,610),(311,610),(312,610),(316,610),(319,610),(322,610),(325,610),(334,610),(334,610),(335,610),(338,610),(611,624),(611,624),(611,624),(611,624),(25,611),(110,611),(157,611),(205,611),(215,611),(239,611),(251,611),(254,611),(276,611),(283,611),(289,611),(297,611),(301,611),(312,611),(317,611),(317,611),(320,611),(322,611),(326,611),(329,611),(329,611),(330,611),(340,611),(341,611),(341,611),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(130,612),(212,612),(216,612),(224,612),(239,612),(248,612),(266,612),(267,612),(286,612),(292,612),(296,612),(298,612),(315,612),(315,612),(316,612),(318,612),(318,612),(326,612),(329,612),(329,612),(333,612),(337,612),(340,612),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(192,613),(204,613),(209,613),(232,613),(244,613),(257,613),(266,613),(282,613),(288,613),(297,613),(297,613),(311,613),(311,613),(317,613),(324,613),(324,613),(325,613),(326,613),(333,613),(335,613),(338,613),(614,624),(614,624),(614,624),(614,624),(614,624),(614,624),(113,614),(188,614),(204,614),(210,614),(235,614),(259,614),(262,614),(282,614),(283,614),(289,614),(291,614),(301,614),(311,614),(313,614),(314,614),(319,614),(327,614),(327,614),(328,614),(330,614),(332,614),(338,614),(615,624),(615,624),(615,624),(615,624),(615,624),(615,624),(615,624),(24,615),(154,615),(182,615),(201,615),(215,615),(219,615),(231,615),(234,615),(263,615),(273,615),(274,615),(285,615),(287,615),(287,615),(303,615),(307,615),(311,615),(314,615),(316,615),(320,615),(321,615),(321,615),(324,615),(331,615),(331,615),(332,615),(333,615),(335,615),(336,615),(338,615),(343,615),(616,624),(616,624),(616,624),(616,624),(616,624),(106,616),(111,616),(158,616),(183,616),(231,616),(238,616),(242,616),(253,616),(257,616),(271,616),(280,616),(289,616),(296,616),(300,616),(315,616),(315,616),(318,616),(327,616),(331,616),(334,616),(336,616),(343,616),(617,624),(617,624),(617,624),(152,617),(159,617),(200,617),(268,617),(270,617),(273,617),(309,617),(314,617),(330,617),(338,617),(343,617),(618,624),(96,618),(262,618),(279,618)]
theorem s71_62_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_62 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_62 refss71_62 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_62 rfl (by decide +kernel) (by decide +kernel)
def s71_63 := job71.block.steps[63]'(by decide +kernel)
def caps71_63 : List (ℕ×ℕ) := [(6237696,646241),(6256768,647196),(6277376,649992),(6289664,651616),(6297600,652574),(6306688,653694),(6319104,655293),(6324608,655969),(6342144,657430),(6342272,657430),(6344064,657430),(6358656,657430),(6363648,657840),(6365568,658141),(6375680,659575),(6384896,660802),(6389760,661416),(6393856,661986),(6407168,663679),(6408832,663856),(6412288,664357),(6415232,664677),(6424832,665831),(6430592,666617),(6431616,666745),(6442368,667717),(6443392,667717),(6446976,667717),(6452736,667717),(6456704,667717),(6461824,667717),(6462976,667764),(6474240,669462),(6476032,669685),(6481920,670495),(6483840,670759),(6485888,671041),(6500736,672938),(6501504,673018),(6502016,673092),(6505344,673511),(6507264,673781),(6509824,674126),(6515840,674852),(6518144,675170),(6520448,675397),(6527104,676241),(6528128,676374),(6535296,677313),(6541824,678029),(6548352,678829),(6553856,679292),(6555904,679292),(6557056,679292),(6564224,679292),(6564864,679292),(6572800,679292),(6572928,679292),(6579456,679710),(6585600,680615),(6586496,680744),(6588288,680986),(6593280,681692),(6606720,683459),(6608640,683718),(6610688,683994),(6610816,683994),(6613888,684358),(6617344,684831),(6620544,685265),(6625664,685916),(6626304,685916),(6636544,687211),(6637312,687327),(6639872,687693),(6643072,688071),(6646784,688479),(6659840,690076),(6660352,690132),(6664576,690448),(6666368,690448),(6666880,690448),(6672384,690448),(6676480,690448),(6677248,690448),(6680064,690448),(6686336,690448),(6689280,690800),(6693760,691433),(6695680,691716),(6696448,691838),(6710144,693678),(6711680,693866),(6712960,694071),(6715136,694370),(6719872,694938),(6722176,695281),(6724736,695592),(6731392,696421),(6733056,696646),(6734464,696781),(6734592,696874),(6740224,697583),(6741376,697695),(6745088,698128),(6756224,699500),(6759296,699902),(6759552,699902),(6769664,701232),(6774656,701741),(6776960,701970),(6778368,701970),(6778752,701970),(6785920,701970),(6788352,701970),(6790016,701970),(6790272,701970),(6798464,701970),(6801536,702007),(6802816,702226),(6807424,702929),(6813440,703790),(6814080,703884),(6819456,704587),(6825728,705444),(6828288,705780),(6833664,706460),(6841600,707509),(6844160,707853),(6845056,707943),(6845440,707943),(6847488,708219),(6855040,709217),(6856960,709423),(6860160,709776),(6864128,710316),(6864512,710371),(6868608,710884),(6874624,711566),(6881408,712440),(6882816,712597),(6883968,712754),(6888704,713263),(6890112,713441),(6891776,713655),(6894592,713806),(6899072,713806),(6904960,713806),(6905472,713806),(6907264,713806),(6907776,713806),(6908032,713806),(6912000,713806),(6916992,713806),(6920576,714234),(6925824,715016),(6926848,715152),(6927616,715258),(6935040,716279),(6938240,716718),(6939264,716848),(6946048,717728),(6949248,718161),(6951296,718439),(6952704,718577),(6952832,718651),(6960000,719523),(6963840,720055),(6966272,720334),(6967168,720430),(6969728,720733),(6969856,720805),(6977536,721725),(6981120,722207),(6981376,722207),(6988288,723121),(6989440,723260),(6992512,723534),(6997248,724118),(7004928,725099),(7005056,725099),(7005696,725207),(7008384,725441),(7012992,725990),(7013248,726005),(7014272,726005),(7017856,726005),(7022848,726005),(7023104,726005),(7029120,726005),(7029632,726005),(7030016,726005),(7032320,726005),(7039872,726123),(7043456,726693),(7044864,726903),(7048832,727477),(7051776,727890),(7054592,728263),(7060864,729094),(7066368,729815),(7069312,730237),(7069952,730295),(7070848,730431),(7076608,731149),(7077632,731302),(7078912,731461),(7082240,731888),(7084416,732159),(7087360,732533),(7092224,733140),(7096320,733685),(7096960,733685),(7098240,733924),(7104384,734662),(7109248,735192),(7114752,735875),(7116544,736165),(7121664,736789),(7131648,738009),(7132672,738013),(7134720,738013),(7137664,738013),(7141120,738013),(7142144,738013),(7147520,738013),(7148800,738013),(7159552,738371),(7162624,738834),(7167488,739536),(7168000,739602),(7178112,740963),(7183744,741709),(7187840,742245),(7195520,743234),(7196416,743388),(7202688,744167),(7208832,744940),(7209088,744940),(7212928,745466),(7232256,747883),(7232384,747883),(7235968,748325),(7252352,749831),(7256320,749831),(7263616,749831),(7272832,749831),(7280256,750771),(7295616,752873),(7306880,754387),(7318272,755804),(7325056,756666),(7339904,758488),(7365504,761638),(7387136,762064)]
def refss71_63 : List (ℕ×ℕ) := [(606,624),(176,606),(266,606),(290,606),(301,606),(312,606),(325,606),(330,606),(607,624),(607,624),(607,624),(607,624),(123,607),(157,607),(228,607),(259,607),(270,607),(279,607),(300,607),(302,607),(307,607),(310,607),(320,607),(326,607),(327,607),(608,624),(608,624),(608,624),(608,624),(608,624),(608,624),(31,608),(215,608),(223,608),(246,608),(252,608),(257,608),(288,608),(289,608),(290,608),(295,608),(298,608),(301,608),(309,608),(312,608),(314,608),(321,608),(322,608),(329,608),(334,608),(339,608),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(124,609),(197,609),(203,609),(213,609),(236,609),(273,609),(277,609),(281,609),(281,609),(286,609),(292,609),(297,609),(304,609),(304,609),(316,609),(317,609),(320,609),(323,609),(326,609),(337,609),(337,609),(610,624),(610,624),(610,624),(610,624),(610,624),(610,624),(610,624),(610,624),(113,610),(178,610),(194,610),(199,610),(256,610),(260,610),(263,610),(269,610),(278,610),(282,610),(287,610),(297,610),(299,610),(301,610),(302,610),(309,610),(310,610),(314,610),(325,610),(328,610),(328,610),(337,610),(340,610),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(25,611),(110,611),(176,611),(217,611),(221,611),(242,611),(261,611),(267,611),(278,611),(292,611),(296,611),(297,611),(297,611),(300,611),(310,611),(312,611),(315,611),(319,611),(320,611),(324,611),(329,611),(335,611),(336,611),(337,611),(340,611),(341,611),(342,611),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(125,612),(191,612),(198,612),(203,612),(238,612),(249,612),(252,612),(269,612),(276,612),(280,612),(282,612),(283,612),(294,612),(300,612),(303,612),(304,612),(307,612),(307,612),(316,612),(320,612),(320,612),(327,612),(328,612),(330,612),(334,612),(340,612),(340,612),(340,612),(342,612),(345,612),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(613,624),(67,613),(155,613),(172,613),(204,613),(220,613),(232,613),(253,613),(267,613),(274,613),(275,613),(277,613),(287,613),(289,613),(291,613),(296,613),(299,613),(303,613),(309,613),(314,613),(314,613),(316,613),(322,613),(326,613),(331,613),(333,613),(337,613),(344,613),(614,624),(614,624),(614,624),(614,624),(614,624),(614,624),(614,624),(114,614),(166,614),(206,614),(209,614),(250,614),(265,614),(274,614),(288,614),(290,614),(299,614),(307,614),(307,614),(312,614),(331,614),(331,614),(334,614),(615,624),(615,624),(615,624),(615,624),(175,615),(252,615),(279,615),(297,615),(306,615),(322,615),(343,615),(616,624)]
theorem s71_63_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_63 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_63 refss71_63 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_63 rfl (by decide +kernel) (by decide +kernel)
def s71_64 := job71.block.steps[64]'(by decide +kernel)
def caps71_64 : List (ℕ×ℕ) := [(6012416,624085),(6032768,626211),(6054400,626406),(6062592,627643),(6074240,629214),(6081152,630133),(6095616,632005),(6099200,632460),(6110464,633891),(6117760,634735),(6117888,634735),(6126336,635807),(6137600,636413),(6141952,636413),(6143872,636413),(6159488,637329),(6163456,637885),(6163712,637936),(6168704,638606),(6180608,640223),(6182784,640465),(6183552,640580),(6195968,642207),(6197632,642386),(6204416,643248),(6206848,643548),(6212736,644309),(6215424,644568),(6224640,645728),(6227200,646009),(6228736,646241),(6232832,646241),(6234752,646241),(6245632,646241),(6250880,646276),(6255616,647026),(6255744,647051),(6260992,647807),(6263552,648155),(6265088,648366),(6272896,649420),(6277120,649992),(6278016,650107),(6280320,650408),(6282112,650596),(6290048,651616),(6295936,652395),(6300800,652963),(6301056,653076),(6302592,653269),(6312576,654515),(6317312,655020),(6320384,655428),(6321536,655556),(6324224,655879),(6325888,656111),(6328448,656401),(6330880,656711),(6331520,656765),(6343296,657430),(6346624,657430),(6346752,657430),(6349184,657430),(6359424,657430),(6362112,657589),(6365312,658100),(6368128,658519),(6375168,659489),(6377600,659830),(6379264,660047),(6380160,660173),(6385024,660802),(6387456,661126),(6392832,661856),(6394496,662063),(6402432,663063),(6405376,663441),(6405888,663494),(6411648,664265),(6420224,665349),(6420864,665349),(6428160,666321),(6430464,666617),(6431360,666685),(6431744,666745),(6433152,666884),(6435072,667158),(6437120,667432),(6444928,667717),(6451072,667717),(6451968,667717),(6459904,667717),(6465792,668230),(6469760,668823),(6472704,669240),(6474880,669543),(6475392,669602),(6477696,669934),(6487424,671245),(6488960,671413),(6490112,671583),(6491776,671801),(6496768,672419),(6502272,673173),(6505088,673511),(6509184,674050),(6511488,674341),(6516736,674964),(6521984,675636),(6526464,676154),(6529024,676496),(6530944,676769),(6534016,677126),(6535040,677171),(6542208,678100),(6547072,678662),(6548096,678829),(6548992,679010),(6555648,679292),(6557952,679292),(6565376,679292),(6568448,679292),(6569728,679292),(6577024,679297),(6582528,680177),(6583424,680312),(6583936,680381),(6584064,680398),(6590080,681228),(6596224,682070),(6597504,682240),(6599680,682522),(6603776,683102),(6609152,683782),(6609536,683848),(6613248,684282),(6615808,684637),(6621824,685366),(6625024,685820),(6633088,686807),(6636032,687211),(6639488,687566),(6640256,687693),(6647936,688607),(6652032,689162),(6652288,689162),(6653184,689312),(6663936,690448),(6665728,690448),(6667008,690448),(6672000,690448),(6672384,690448),(6676608,690448),(6684032,690448),(6690176,690906),(6693376,691388),(6693632,691417),(6695040,691621),(6696576,691838),(6702080,692606),(6704000,692885),(6705152,693028),(6709376,693581),(6714368,694258),(6715136,694370),(6716544,694547),(6718464,694803),(6720000,695004),(6724736,695592),(6730624,696331),(6734976,696874),(6735232,696874),(6736128,697072),(6746880,698367),(6747136,698367),(6747264,698367),(6750336,698849),(6756608,699635),(6758656,699763),(6759424,699902),(6759680,699902),(6762496,700318),(6765952,700760),(6768640,701075),(6773120,701560),(6777728,701970),(6778752,701970),(6780160,701970),(6783872,701970),(6787200,701970),(6788864,701970),(6798592,701970),(6799488,701970),(6799616,701970),(6802560,702180),(6806016,702728),(6810112,703316),(6810880,703422),(6813440,703790),(6818432,704473),(6818560,704473),(6823040,705091),(6823168,705103),(6823424,705149),(6823680,705149),(6831616,706202),(6836480,706815),(6837760,707024),(6839680,707267),(6840960,707426),(6849152,708430),(6851456,708692),(6853120,708943),(6854656,709105),(6861312,710005),(6861824,710005),(6866688,710627),(6872576,711323),(6872704,711424),(6873600,711424),(6880768,712297),(6881536,712440),(6883584,712754),(6892416,713777),(6895360,713806),(6897280,713806),(6906112,713806),(6906752,713806),(6910720,713806),(6911360,713806),(6918016,713806),(6927872,715304),(6930048,715601),(6930944,715720),(6931200,715774),(6938880,716799),(6945920,717728),(6946304,717792),(6954752,718872),(6961792,719779),(6966016,720334),(6978560,721841),(6979328,721961),(6986752,722858),(6996352,724080),(6997376,724118),(7009408,725613),(7014784,726005),(7032448,726005),(7036160,726005),(7056512,728518),(7058048,728748),(7083264,731978),(7109376,735276),(7116032,736025)]
def refss71_64 : List (ℕ×ℕ) := [(319,603),(604,624),(94,604),(202,604),(251,604),(269,604),(295,604),(300,604),(314,604),(321,604),(321,604),(329,604),(605,624),(605,624),(605,624),(173,605),(204,605),(206,605),(230,605),(267,605),(271,605),(273,605),(295,605),(297,605),(306,605),(309,605),(315,605),(318,605),(327,605),(329,605),(606,624),(606,624),(606,624),(606,624),(23,606),(163,606),(165,606),(208,606),(221,606),(228,606),(255,606),(266,606),(268,606),(273,606),(276,606),(290,606),(299,606),(305,606),(306,606),(308,606),(319,606),(323,606),(326,606),(327,606),(329,606),(331,606),(333,606),(335,606),(335,606),(607,624),(607,624),(607,624),(607,624),(607,624),(83,607),(153,607),(184,607),(226,607),(236,607),(242,607),(245,607),(259,607),(265,607),(277,607),(280,607),(293,607),(297,607),(298,607),(306,607),(316,607),(316,607),(323,607),(326,607),(326,607),(327,607),(328,607),(330,607),(331,607),(608,624),(608,624),(608,624),(608,624),(136,608),(185,608),(206,608),(218,608),(220,608),(230,608),(261,608),(265,608),(268,608),(271,608),(281,608),(291,608),(295,608),(301,608),(304,608),(310,608),(316,608),(320,608),(323,608),(325,608),(327,608),(328,608),(334,608),(338,608),(339,608),(340,608),(609,624),(609,624),(609,624),(609,624),(609,624),(0,609),(171,609),(180,609),(184,609),(185,609),(222,609),(246,609),(250,609),(256,609),(267,609),(278,609),(279,609),(285,609),(289,609),(298,609),(303,609),(312,609),(316,609),(319,609),(320,609),(327,609),(331,609),(331,609),(332,609),(610,624),(610,624),(610,624),(610,624),(610,624),(610,624),(610,624),(129,610),(175,610),(177,610),(189,610),(200,610),(229,610),(237,610),(241,610),(254,610),(267,610),(269,610),(272,610),(276,610),(279,610),(287,610),(296,610),(302,610),(302,610),(304,610),(316,610),(316,610),(316,610),(320,610),(326,610),(327,610),(328,610),(328,610),(331,610),(334,610),(336,610),(339,610),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(611,624),(99,611),(161,611),(198,611),(203,611),(217,611),(239,611),(239,611),(253,611),(254,611),(255,611),(255,611),(274,611),(283,611),(285,611),(289,611),(291,611),(302,611),(305,611),(307,611),(309,611),(317,611),(317,611),(322,611),(327,611),(328,611),(328,611),(334,611),(335,611),(337,611),(343,611),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(612,624),(205,612),(217,612),(221,612),(223,612),(251,612),(269,612),(270,612),(286,612),(297,612),(303,612),(317,612),(318,612),(325,612),(333,612),(334,612),(343,612),(613,624),(613,624),(613,624),(239,613),(245,613),(297,613),(326,613),(332,613)]
theorem s71_64_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_64 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_64 refss71_64 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_64 rfl (by decide +kernel) (by decide +kernel)
def s71_65 := job71.block.steps[65]'(by decide +kernel)
def caps71_65 : List (ℕ×ℕ) := [(5793408,601195),(5809664,603300),(5829248,605506),(5842816,605506),(5850752,605862),(5862528,607565),(5874944,609202),(5884416,610429),(5891072,611300),(5898880,612290),(5905152,613069),(5908864,613541),(5922560,615234),(5926016,615666),(5926528,615666),(5939328,615811),(5946240,615811),(5948800,615811),(5948928,615811),(5956864,616849),(5967488,618314),(5974656,619285),(5975808,619444),(5977728,619677),(5987840,620955),(5989632,621186),(5995648,621965),(6000000,622533),(6003200,622946),(6007296,623444),(6012800,624085),(6015872,624468),(6021120,625126),(6028672,626123),(6037504,626211),(6037888,626211),(6038656,626211),(6039168,626211),(6039680,626211),(6044672,626211),(6055936,626662),(6059264,627151),(6060288,627304),(6061056,627421),(6064640,627933),(6072320,628982),(6080768,630077),(6084480,630566),(6086400,630844),(6089344,631201),(6089472,631201),(6091392,631432),(6095616,632005),(6099712,632544),(6100480,632637),(6106496,633346),(6107776,633569),(6112896,634130),(6119552,634990),(6122496,635398),(6124416,635526),(6127232,635939),(6132736,636413),(6135936,636413),(6142976,636413),(6143872,636413),(6144640,636413),(6146944,636413),(6148736,636413),(6160512,637466),(6160640,637490),(6163840,637946),(6165376,638158),(6169600,638743),(6180096,640133),(6187648,641115),(6187904,641155),(6188928,641258),(6195712,642130),(6195840,642148),(6198656,642539),(6199552,642662),(6200960,642839),(6211328,644093),(6212352,644219),(6213376,644332),(6219648,645169),(6223744,645600),(6228096,646141),(6230400,646241),(6235776,646241),(6239232,646241),(6241024,646241),(6242560,646241),(6248832,646241),(6250880,646276),(6251776,646427),(6259072,647526),(6262656,648036),(6263936,648209),(6264448,648267),(6268288,648791),(6277120,649992),(6278912,650227),(6287360,651307),(6287872,651385),(6290176,651682),(6290432,651697),(6292992,652035),(6294400,652214),(6301056,653076),(6303488,653376),(6307328,653804),(6310144,654160),(6313856,654642),(6313984,654642),(6322432,655695),(6325632,656111),(6333696,657025),(6333824,657025),(6338688,657430),(6338816,657430),(6340992,657430),(6343296,657430),(6352128,657430),(6353664,657430),(6354432,657430),(6356480,657430),(6356608,657430),(6357760,657430),(6363648,657840),(6365824,658173),(6374400,659398),(6374784,659456),(6375680,659575),(6380032,660173),(6382592,660519),(6385792,660904),(6392704,661853),(6395008,662132),(6396544,662353),(6398720,662574),(6398848,662638),(6403712,663224),(6408704,663856),(6410112,664054),(6411136,664152),(6411776,664265),(6412288,664357),(6412672,664357),(6422528,665585),(6422656,665585),(6424448,665831),(6429824,666482),(6431744,666745),(6432256,666745),(6437760,667450),(6443520,667717),(6447488,667717),(6448128,667717),(6448256,667717),(6452736,667717),(6453760,667717),(6455680,667717),(6456704,667717),(6464128,667959),(6466688,668362),(6468608,668643),(6468736,668672),(6469376,668757),(6477056,669842),(6478464,670047),(6484224,670806),(6487936,671302),(6489344,671468),(6490752,671639),(6499328,672783),(6501504,673018),(6502272,673173),(6504704,673434),(6507648,673871),(6511616,674341),(6514048,674644),(6515840,674852),(6518656,675170),(6521216,675523),(6526464,676154),(6526976,676241),(6530816,676769),(6533504,677032),(6538240,677587),(6541696,678029),(6542336,678187),(6548992,679010),(6553088,679292),(6554752,679292),(6557056,679292),(6557184,679292),(6564864,679292),(6565888,679292),(6567552,679292),(6572800,679292),(6572928,679292),(6573312,679292),(6573440,679292),(6575104,679292),(6579456,679710),(6584192,680414),(6590080,681228),(6593664,681729),(6594176,681795),(6594944,681909),(6597248,682204),(6606976,683511),(6608896,683718),(6616320,684667),(6618880,685009),(6623872,685625),(6625024,685820),(6628480,686219),(6628864,686320),(6631296,686589),(6640512,687693),(6642816,687996),(6646144,688479),(6649984,688888),(6659968,690076),(6660224,690076),(6664704,690448),(6672384,690448),(6674944,690448),(6678528,690448),(6684672,690448),(6691200,691065),(6696064,691771),(6698880,692170),(6707200,693313),(6717568,694680),(6718464,694803),(6721792,695219),(6738048,697283),(6738816,697375),(6740992,697695),(6757632,699725),(6759808,699934),(6776960,701970),(6783744,701970),(6796928,701970),(6797824,701970),(6818688,704516),(6841600,707509),(6855040,709217)]
def refss71_65 : List (ℕ×ℕ) := [(284,601),(308,601),(602,624),(602,624),(113,602),(226,602),(265,602),(284,602),(295,602),(305,602),(313,602),(317,602),(330,602),(333,602),(333,602),(603,624),(603,624),(603,624),(603,624),(181,603),(239,603),(261,603),(263,603),(268,603),(287,603),(290,603),(299,603),(305,603),(309,603),(313,603),(319,603),(322,603),(327,603),(334,603),(604,624),(604,624),(604,624),(604,624),(604,624),(604,624),(128,604),(175,604),(184,604),(191,604),(214,604),(245,604),(268,604),(276,604),(280,604),(285,604),(285,604),(288,604),(295,604),(301,604),(302,604),(309,604),(311,604),(316,604),(323,604),(326,604),(327,604),(330,604),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(182,605),(183,605),(206,605),(215,605),(234,605),(265,605),(281,605),(281,605),(283,605),(294,605),(294,605),(298,605),(300,605),(302,605),(314,605),(315,605),(316,605),(322,605),(326,605),(330,605),(606,624),(606,624),(606,624),(606,624),(606,624),(606,624),(23,606),(91,606),(195,606),(217,606),(223,606),(225,606),(240,606),(266,606),(270,606),(286,606),(287,606),(290,606),(291,606),(295,606),(297,606),(306,606),(309,606),(313,606),(316,606),(320,606),(320,606),(328,606),(331,606),(337,606),(337,606),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(123,607),(160,607),(223,607),(225,607),(228,607),(245,607),(253,607),(261,607),(276,607),(281,607),(284,607),(287,607),(287,607),(295,607),(302,607),(304,607),(305,607),(306,607),(307,607),(307,607),(318,607),(318,607),(320,607),(325,607),(327,607),(327,607),(332,607),(608,624),(608,624),(608,624),(608,624),(608,624),(608,624),(608,624),(608,624),(107,608),(151,608),(174,608),(176,608),(181,608),(228,608),(234,608),(253,608),(263,608),(266,608),(269,608),(286,608),(289,608),(291,608),(294,608),(299,608),(304,608),(307,608),(309,608),(312,608),(315,608),(320,608),(321,608),(325,608),(327,608),(331,608),(334,608),(335,608),(340,608),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(609,624),(124,609),(186,609),(222,609),(237,609),(239,609),(242,609),(249,609),(273,609),(277,609),(290,609),(294,609),(301,609),(303,609),(307,609),(308,609),(310,609),(320,609),(322,609),(326,609),(329,609),(337,609),(337,609),(610,624),(610,624),(610,624),(610,624),(610,624),(148,610),(197,610),(214,610),(248,610),(274,610),(276,610),(282,610),(306,610),(307,610),(309,610),(326,610),(328,610),(611,624),(611,624),(611,624),(611,624),(240,611),(292,611),(310,611)]
theorem s71_65_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_65 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_65 refss71_65 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_65 rfl (by decide +kernel) (by decide +kernel)
def s71_66 := job71.block.steps[66]'(by decide +kernel)
def caps71_66 : List (ℕ×ℕ) := [(5581184,578928),(5597056,581060),(5613440,583192),(5627776,584989),(5631616,585464),(5643264,586905),(5651200,586944),(5659904,586944),(5670272,587687),(5673856,588212),(5676928,588638),(5688320,590174),(5691520,590582),(5693696,590866),(5703936,592241),(5712512,593277),(5713664,593472),(5719552,594191),(5732224,595723),(5732864,595858),(5735936,596259),(5736192,596259),(5747200,596272),(5753600,596272),(5754752,596272),(5762944,597114),(5764480,597343),(5769856,598098),(5776384,598971),(5778176,599220),(5784448,600062),(5786368,600318),(5791488,600974),(5798528,601905),(5802368,602336),(5803392,602521),(5803520,602521),(5818112,604307),(5819648,604546),(5821568,604796),(5822720,604929),(5824640,605164),(5825792,605324),(5832320,605506),(5835392,605506),(5840000,605506),(5848448,605506),(5848576,605506),(5852928,606194),(5861760,607442),(5863936,607764),(5869696,608543),(5872768,608924),(5873664,609041),(5874688,609202),(5878528,609673),(5884672,610496),(5886080,610650),(5892864,611513),(5900928,612534),(5902848,612753),(5907968,613425),(5908352,613425),(5912704,614030),(5913856,614163),(5918208,614693),(5922944,615234),(5927424,615811),(5932800,615811),(5935232,615811),(5937408,615811),(5941760,615811),(5956864,616849),(5957120,616882),(5958144,617021),(5958784,617118),(5959040,617157),(5964032,617837),(5972736,619041),(5976704,619562),(5978112,619733),(5978496,619797),(5982976,620367),(5987072,620877),(5993472,621694),(5995392,621965),(5998976,622435),(6008192,623519),(6008704,623617),(6012672,624085),(6014848,624335),(6016000,624468),(6022400,625265),(6022912,625407),(6025600,625681),(6025984,625681),(6035712,626211),(6040064,626211),(6042240,626211),(6045696,626211),(6056192,626698),(6057728,626935),(6061184,627438),(6062720,627663),(6064640,627933),(6070016,628648),(6070784,628757),(6073472,629123),(6073856,629159),(6080640,630077),(6086016,630767),(6095488,632005),(6097920,632275),(6099584,632472),(6100992,632637),(6102912,632933),(6110464,633891),(6116864,634612),(6119808,634990),(6121344,635263),(6122880,635398),(6124032,635526),(6124544,635592),(6126336,635807),(6131968,636413),(6133632,636413),(6139136,636413),(6141568,636413),(6143744,636413),(6151296,636413),(6152192,636413),(6155520,636765),(6156544,636878),(6163200,637863),(6165376,638158),(6171264,638959),(6173056,639191),(6174848,639455),(6176000,639592),(6185472,640839),(6185984,640903),(6189056,641314),(6190464,641479),(6194304,641952),(6197248,642368),(6200192,642746),(6210304,643976),(6212480,644219),(6213504,644332),(6215552,644634),(6215936,644687),(6221952,645465),(6223744,645600),(6227840,646141),(6230400,646241),(6231168,646241),(6231424,646241),(6237312,646241),(6239488,646241),(6241280,646241),(6248832,646241),(6251904,646447),(6252160,646489),(6263936,648209),(6264064,648233),(6264448,648267),(6267392,648678),(6267648,648714),(6273792,649513),(6274944,649659),(6277376,649992),(6280192,650342),(6282880,650731),(6283520,650797),(6286976,651231),(6290176,651682),(6292096,651874),(6298496,652667),(6300544,652963),(6301952,653168),(6303360,653335),(6307200,653804),(6312576,654515),(6316160,654898),(6317824,655155),(6318464,655155),(6322560,655695),(6322944,655695),(6327552,656261),(6331264,656711),(6333056,657025),(6333440,657025),(6335488,657332),(6337536,657430),(6339328,657430),(6347904,657430),(6348288,657430),(6349184,657430),(6349952,657430),(6357376,657430),(6357632,657430),(6360064,657430),(6365312,658100),(6366976,658346),(6372864,659175),(6373120,659225),(6377088,659760),(6377472,659830),(6382208,660471),(6386048,660965),(6386176,660965),(6386816,661068),(6398720,662574),(6399232,662651),(6400384,662805),(6400640,662847),(6409472,663958),(6415232,664677),(6419456,665236),(6421632,665465),(6421760,665465),(6430848,666617),(6433536,666894),(6439296,667590),(6439808,667717),(6446976,667717),(6448128,667717),(6462080,667717),(6462336,667717),(6467584,668502),(6480128,670263),(6487168,671191),(6489344,671468),(6493952,672072),(6498432,672640),(6511616,674341),(6517376,675075),(6535424,677313),(6537600,677587),(6548480,678829),(6558848,679292),(6580608,679890),(6603520,683043)]
def refss71_66 : List (ℕ×ℕ) := [(210,599),(266,599),(296,599),(314,599),(318,599),(329,599),(600,624),(600,624),(160,600),(194,600),(213,600),(256,600),(264,600),(269,600),(289,600),(301,600),(303,600),(310,600),(323,600),(324,600),(327,600),(327,600),(601,624),(601,624),(601,624),(167,601),(183,601),(218,601),(244,601),(250,601),(266,601),(271,601),(281,601),(293,601),(298,601),(300,601),(300,601),(317,601),(319,601),(321,601),(322,601),(323,601),(325,601),(602,624),(602,624),(602,624),(602,624),(602,624),(155,602),(222,602),(232,602),(251,602),(260,602),(262,602),(265,602),(273,602),(285,602),(287,602),(297,602),(308,602),(310,602),(316,602),(316,602),(321,602),(322,602),(326,602),(330,602),(603,624),(603,624),(603,624),(603,624),(603,624),(181,603),(183,603),(191,603),(196,603),(198,603),(225,603),(256,603),(266,603),(269,603),(270,603),(279,603),(286,603),(296,603),(299,603),(304,603),(314,603),(315,603),(319,603),(321,603),(322,603),(328,603),(329,603),(331,603),(331,603),(604,624),(604,624),(604,624),(604,624),(133,604),(158,604),(192,604),(203,604),(214,604),(237,604),(240,604),(249,604),(250,604),(268,604),(279,604),(295,604),(298,604),(300,604),(302,604),(305,604),(314,604),(320,604),(323,604),(325,604),(326,604),(327,604),(327,604),(329,604),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(113,605),(130,605),(202,605),(215,605),(240,605),(246,605),(252,605),(255,605),(277,605),(278,605),(283,605),(286,605),(292,605),(296,605),(301,605),(313,605),(315,605),(316,605),(318,605),(319,605),(325,605),(326,605),(330,605),(606,624),(606,624),(606,624),(606,624),(606,624),(606,624),(606,624),(98,606),(108,606),(223,606),(223,606),(225,606),(237,606),(238,606),(257,606),(260,606),(266,606),(272,606),(278,606),(279,606),(285,606),(290,606),(293,606),(302,606),(305,606),(307,606),(308,606),(313,606),(319,606),(322,606),(324,606),(324,606),(328,606),(328,606),(332,606),(335,606),(337,606),(337,606),(338,606),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(607,624),(153,607),(173,607),(215,607),(217,607),(234,607),(236,607),(251,607),(262,607),(262,607),(264,607),(287,607),(288,607),(290,607),(290,607),(303,607),(310,607),(315,607),(317,607),(317,607),(326,607),(328,607),(333,607),(608,624),(608,624),(608,624),(608,624),(608,624),(163,608),(240,608),(261,608),(266,608),(276,608),(284,608),(304,608),(311,608),(329,608),(331,608),(339,608),(609,624),(146,609),(266,609)]
theorem s71_66_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_66 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_66 refss71_66 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_66 rfl (by decide +kernel) (by decide +kernel)
def s71_67 := job71.block.steps[67]'(by decide +kernel)
def caps71_67 : List (ℕ×ℕ) := [(5379328,559564),(5395840,559615),(5412992,562110),(5423872,563550),(5431936,564570),(5438976,565447),(5449856,566841),(5455360,567483),(5467264,568392),(5469312,568392),(5472640,568392),(5482368,568392),(5490560,569619),(5490816,569660),(5497984,570650),(5509248,572143),(5512320,572559),(5512960,572624),(5513984,572747),(5527168,574456),(5529728,574818),(5530880,574920),(5535360,575527),(5541504,576245),(5548416,577105),(5551616,577309),(5556608,577309),(5557248,577309),(5560064,577309),(5568384,577309),(5571072,577418),(5573504,577815),(5574400,577954),(5585280,579502),(5586304,579639),(5589376,580052),(5591424,580308),(5598080,581183),(5600128,581476),(5602816,581799),(5609344,582684),(5610112,582765),(5612672,583103),(5614848,583373),(5614976,583373),(5623936,584492),(5628032,584989),(5628416,585071),(5631488,585464),(5632896,585583),(5640320,586496),(5648128,586944),(5648640,586944),(5651072,586944),(5655552,586944),(5657984,586944),(5659776,586944),(5660288,586944),(5666560,587097),(5669376,587552),(5669888,587623),(5672064,587944),(5681664,589290),(5683968,589603),(5684864,589722),(5685120,589764),(5691904,590640),(5694848,591043),(5696128,591180),(5701632,591934),(5704704,592319),(5705088,592327),(5707136,592619),(5710464,593008),(5715328,593666),(5716096,593779),(5718912,594079),(5725312,594863),(5726464,594993),(5728128,595218),(5736448,596259),(5740416,596272),(5741056,596272),(5741312,596272),(5742976,596272),(5748224,596272),(5753088,596272),(5754880,596272),(5755008,596272),(5756288,596272),(5758592,596432),(5765248,597445),(5771264,598298),(5774592,598745),(5778432,599265),(5778560,599265),(5780352,599502),(5788544,600562),(5791872,601043),(5792640,601117),(5798656,601905),(5801600,602245),(5803008,602426),(5803264,602449),(5803648,602521),(5805184,602698),(5806464,602896),(5813632,603725),(5820160,604546),(5822336,604796),(5825792,605324),(5827584,605459),(5830144,605506),(5841152,605506),(5841792,605506),(5842816,605506),(5844352,605506),(5847552,605506),(5851904,606039),(5854592,606434),(5858432,606980),(5860096,607228),(5870336,608595),(5872384,608878),(5876736,609428),(5881344,610062),(5885056,610496),(5889792,611139),(5894528,611755),(5896960,612034),(5899520,612341),(5900928,612534),(5901184,612534),(5902464,612753),(5912704,614030),(5912832,614030),(5913856,614163),(5921280,615102),(5923072,615234),(5923584,615376),(5930624,615811),(5932544,615811),(5937536,615811),(5937664,615811),(5946240,615811),(5947648,615811),(5947776,615811),(5948032,615811),(5950464,615846),(5951360,615997),(5953152,616291),(5959296,617201),(5966080,618141),(5966336,618174),(5971328,618853),(5975808,619444),(5982848,620367),(5984384,620513),(5985920,620734),(5986688,620835),(5996416,622060),(5997312,622144),(5998208,622339),(5998848,622345),(6000256,622533),(6006016,623264),(6006656,623374),(6011136,623926),(6016000,624468),(6017920,624725),(6022912,625407),(6025984,625681),(6028672,626123),(6030720,626211),(6034944,626211),(6035840,626211),(6041472,626211),(6042368,626211),(6044288,626211),(6048384,626211),(6050560,626211),(6052352,626211),(6054912,626556),(6055936,626662),(6056448,626739),(6059264,627151),(6065536,628037),(6069504,628590),(6074368,629253),(6074496,629253),(6083840,630501),(6084352,630566),(6084736,630596),(6091520,631508),(6091648,631508),(6094208,631844),(6094336,631844),(6097536,632275),(6097792,632275),(6098560,632365),(6101248,632739),(6105216,633239),(6105600,633239),(6108800,633664),(6110976,633891),(6112640,634130),(6115200,634485),(6115840,634485),(6121472,635263),(6125952,635807),(6126976,635939),(6127232,635939),(6130304,636293),(6137344,636413),(6140800,636413),(6140928,636413),(6142208,636413),(6145920,636413),(6150912,636413),(6152448,636413),(6155520,636765),(6159872,637382),(6163200,637863),(6168576,638606),(6171776,639030),(6176128,639594),(6179200,639998),(6187648,641115),(6188416,641184),(6190720,641489),(6199040,642567),(6201984,642941),(6204032,643248),(6204288,643248),(6215552,644634),(6219648,645169),(6222080,645465),(6230400,646241),(6240768,646241),(6241664,646241),(6246016,646241),(6256000,647091),(6261120,647807),(6263040,648095),(6280960,650473),(6282240,650667),(6299904,652865),(6304000,653376),(6308480,653921),(6319104,655293),(6339200,657430),(6359936,657430),(6361344,657454)]
def refss71_67 : List (ℕ×ℕ) := [(597,624),(34,597),(240,597),(270,597),(285,597),(296,597),(310,597),(316,597),(598,624),(598,624),(598,624),(598,624),(192,598),(194,598),(232,598),(266,598),(273,598),(274,598),(276,598),(298,598),(302,598),(303,598),(309,598),(315,598),(322,598),(599,624),(599,624),(599,624),(599,624),(599,624),(62,599),(135,599),(151,599),(230,599),(234,599),(245,599),(251,599),(268,599),(273,599),(278,599),(290,599),(291,599),(295,599),(298,599),(298,599),(309,599),(314,599),(314,599),(318,599),(319,599),(326,599),(600,624),(600,624),(600,624),(600,624),(600,624),(600,624),(600,624),(81,600),(147,600),(154,600),(179,600),(234,600),(243,600),(246,600),(247,600),(265,600),(272,600),(274,600),(285,600),(290,600),(290,600),(293,600),(298,600),(305,600),(306,600),(309,600),(316,600),(317,600),(319,600),(327,600),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(83,601),(189,601),(225,601),(238,601),(251,601),(251,601),(256,601),(275,601),(282,601),(283,601),(293,601),(297,601),(299,601),(299,601),(300,601),(302,601),(304,601),(312,601),(319,601),(321,601),(325,601),(326,601),(602,624),(602,624),(602,624),(602,624),(602,624),(602,624),(138,602),(174,602),(204,602),(214,602),(253,602),(259,602),(269,602),(279,602),(285,602),(293,602),(300,602),(303,602),(306,602),(308,602),(308,602),(310,602),(321,602),(321,602),(322,602),(329,602),(330,602),(331,602),(603,624),(603,624),(603,624),(603,624),(603,624),(603,624),(603,624),(603,624),(23,603),(92,603),(132,603),(200,603),(234,603),(235,603),(252,603),(263,603),(279,603),(281,603),(284,603),(285,603),(300,603),(301,603),(303,603),(303,603),(305,603),(312,603),(313,603),(317,603),(322,603),(324,603),(329,603),(331,603),(334,603),(604,624),(604,624),(604,624),(604,624),(604,624),(604,624),(604,624),(604,624),(604,624),(112,604),(128,604),(137,604),(175,604),(218,604),(235,604),(252,604),(252,604),(275,604),(276,604),(276,604),(289,604),(289,604),(293,604),(293,604),(298,604),(298,604),(299,604),(303,604),(308,604),(308,604),(312,604),(314,604),(316,604),(319,604),(319,604),(325,604),(329,604),(330,604),(330,604),(332,604),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(605,624),(113,605),(177,605),(202,605),(230,605),(242,605),(255,605),(263,605),(281,605),(282,605),(286,605),(299,605),(303,605),(306,605),(306,605),(318,605),(322,605),(325,605),(606,624),(606,624),(606,624),(606,624),(168,606),(208,606),(219,606),(274,606),(277,606),(304,606),(309,606),(314,606),(325,606),(607,624),(607,624),(19,607)]
theorem s71_67_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_67 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_67 refss71_67 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_67 rfl (by decide +kernel) (by decide +kernel)
def s71_68 := job71.block.steps[68]'(by decide +kernel)
def caps71_68 : List (ℕ×ℕ) := [(5184512,539723),(5201792,541766),(5220224,541766),(5227648,542904),(5240576,544678),(5245184,545301),(5262208,547483),(5264128,547739),(5271168,548601),(5283584,550167),(5284224,550287),(5288704,550576),(5303552,550576),(5306752,550576),(5307520,550713),(5312896,551545),(5323648,553049),(5323776,553063),(5327232,553524),(5330944,553994),(5342464,555499),(5342848,555566),(5346048,555951),(5357696,557432),(5358080,557503),(5360384,557823),(5362816,558055),(5369216,558850),(5373184,559355),(5378816,559564),(5385728,559564),(5386496,559564),(5389312,559564),(5394688,559564),(5398656,560077),(5401600,560519),(5405696,561110),(5407744,561390),(5408512,561500),(5415168,562384),(5418368,562836),(5420928,563149),(5423616,563486),(5430144,564335),(5430912,564487),(5438848,565447),(5440768,565718),(5443456,566092),(5443584,566092),(5446912,566491),(5453696,567370),(5455360,567483),(5456256,567599),(5458688,567965),(5459328,568025),(5469184,568392),(5474944,568392),(5477888,568392),(5480704,568392),(5482880,568449),(5483904,568621),(5489536,569481),(5491840,569800),(5499136,570829),(5499264,570829),(5501568,571135),(5506432,571775),(5509760,572211),(5513728,572747),(5514112,572818),(5520000,573536),(5527936,574546),(5529472,574725),(5530368,574833),(5532160,575114),(5533696,575319),(5541504,576245),(5542528,576427),(5544192,576547),(5545216,576666),(5547392,577011),(5548928,577171),(5555840,577309),(5556224,577309),(5565440,577309),(5566592,577309),(5568768,577309),(5571072,577418),(5572224,577661),(5579776,578741),(5581696,579003),(5585024,579467),(5589376,580052),(5591168,580302),(5591680,580351),(5593984,580674),(5595520,580848),(5601664,581664),(5604096,581998),(5605760,582210),(5609472,582684),(5611904,582976),(5618944,583837),(5624448,584556),(5624704,584556),(5625600,584667),(5626368,584762),(5635456,585966),(5636864,586088),(5638400,586251),(5639424,586361),(5643392,586905),(5645312,586944),(5648384,586944),(5650560,586944),(5656448,586944),(5656576,586944),(5663232,586944),(5665152,586944),(5667712,587296),(5670272,587687),(5671168,587818),(5674368,588290),(5678080,588798),(5678720,588880),(5679488,589003),(5683200,589490),(5685504,589809),(5687040,590020),(5690496,590479),(5692288,590695),(5693696,590866),(5695232,591111),(5703680,592165),(5704832,592319),(5705088,592327),(5710464,593008),(5712000,593209),(5715328,593666),(5716992,593871),(5717248,593871),(5725184,594863),(5726720,595099),(5728000,595218),(5728384,595218),(5730432,595486),(5732224,595723),(5732864,595858),(5732992,595858),(5737856,596272),(5741952,596272),(5745280,596272),(5745920,596272),(5749888,596272),(5750528,596272),(5754752,596272),(5760512,596744),(5762944,597114),(5764736,597378),(5766528,597640),(5766784,597662),(5772928,598530),(5776256,598971),(5780992,599597),(5781760,599690),(5783040,599857),(5786752,600367),(5786880,600371),(5789696,600762),(5796352,601569),(5798272,601811),(5800448,602101),(5802880,602426),(5806336,602896),(5811840,603519),(5812736,603630),(5813504,603725),(5816448,604078),(5818752,604427),(5821440,604720),(5825792,605324),(5829376,605506),(5829632,605506),(5831168,605506),(5832320,605506),(5837440,605506),(5842688,605506),(5846912,605506),(5847296,605506),(5849856,605706),(5854592,606434),(5858944,607062),(5863168,607647),(5864064,607764),(5867008,608165),(5869824,608548),(5875328,609257),(5876864,609492),(5878016,609605),(5880832,609996),(5882624,610208),(5884416,610429),(5885952,610650),(5886592,610727),(5896960,612034),(5897856,612130),(5898368,612228),(5906560,613186),(5907072,613312),(5907968,613425),(5912576,614030),(5914240,614163),(5917952,614693),(5926528,615666),(5927168,615811),(5927552,615811),(5930624,615811),(5933056,615811),(5941632,615811),(5942272,615811),(5949824,615811),(5952768,616229),(5955712,616673),(5959040,617157),(5970176,618676),(5974656,619285),(5974784,619285),(5976832,619562),(5977728,619677),(5985920,620734),(5996416,622060),(6000768,622646),(6016000,624468),(6017792,624725),(6020096,624998),(6026752,625831),(6035968,626211),(6037376,626211),(6056192,626698),(6060800,627384),(6074240,629214),(6077184,629629),(6093312,631675),(6112768,634130),(6128000,636047)]
def refss71_68 : List (ℕ×ℕ) := [(301,594),(595,624),(595,624),(186,595),(249,595),(262,595),(294,595),(297,595),(306,595),(320,595),(320,595),(596,624),(596,624),(596,624),(75,596),(177,596),(238,596),(238,596),(250,596),(260,596),(284,596),(285,596),(290,596),(306,596),(307,596),(310,596),(312,596),(319,596),(323,596),(597,624),(597,624),(597,624),(597,624),(597,624),(136,597),(176,597),(207,597),(218,597),(222,597),(247,597),(257,597),(263,597),(269,597),(282,597),(284,597),(296,597),(299,597),(303,597),(303,597),(307,597),(315,597),(316,597),(317,597),(320,597),(320,597),(598,624),(598,624),(598,624),(598,624),(38,598),(104,598),(184,598),(201,598),(237,598),(237,598),(245,598),(259,598),(267,598),(276,598),(277,598),(287,598),(299,598),(301,598),(302,598),(305,598),(307,598),(315,598),(317,598),(318,598),(319,598),(321,598),(323,598),(599,624),(599,624),(599,624),(599,624),(599,624),(62,599),(113,599),(202,599),(213,599),(229,599),(245,599),(251,599),(252,599),(258,599),(262,599),(276,599),(280,599),(283,599),(290,599),(293,599),(303,599),(310,599),(310,599),(311,599),(312,599),(322,599),(323,599),(324,599),(325,599),(329,599),(600,624),(600,624),(600,624),(600,624),(600,624),(600,624),(600,624),(113,600),(160,600),(170,600),(198,600),(219,600),(222,600),(226,600),(240,600),(248,600),(252,600),(262,600),(266,600),(269,600),(273,600),(288,600),(290,600),(290,600),(298,600),(300,600),(305,600),(307,600),(307,600),(316,600),(318,600),(319,600),(319,600),(321,600),(323,600),(324,600),(324,600),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(601,624),(131,601),(167,601),(185,601),(199,601),(200,601),(232,601),(244,601),(258,601),(260,601),(263,601),(271,601),(272,601),(278,601),(289,601),(292,601),(295,601),(299,601),(304,601),(310,601),(311,601),(312,601),(315,601),(318,601),(320,601),(325,601),(602,624),(602,624),(602,624),(602,624),(602,624),(602,624),(602,624),(602,624),(96,602),(174,602),(207,602),(228,602),(232,602),(243,602),(252,602),(266,602),(270,602),(272,602),(278,602),(281,602),(284,602),(287,602),(288,602),(303,602),(304,602),(305,602),(314,602),(315,602),(316,602),(321,602),(322,602),(326,602),(333,602),(603,624),(603,624),(603,624),(603,624),(603,624),(603,624),(603,624),(123,603),(169,603),(198,603),(248,603),(261,603),(261,603),(266,603),(268,603),(284,603),(300,603),(306,603),(322,603),(324,603),(326,603),(332,603),(604,624),(604,624),(133,604),(189,604),(251,604),(260,604),(291,604),(316,604),(330,604)]
theorem s71_68_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_68 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_68 refss71_68 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_68 rfl (by decide +kernel) (by decide +kernel)
def s71_69 := job71.block.steps[69]'(by decide +kernel)
def caps71_69 : List (ℕ×ℕ) := [(5097216,530797),(5113216,532809),(5129600,533382),(5140736,533921),(5149056,535127),(5156864,536202),(5169664,537872),(5175680,538641),(5183744,539631),(5192576,540740),(5195648,541188),(5201024,541766),(5211648,541766),(5214976,541766),(5218816,541766),(5225984,542651),(5236992,544203),(5238784,544425),(5242496,544945),(5255040,546537),(5260032,547222),(5260672,547305),(5268992,548342),(5277952,549446),(5281664,549921),(5284480,550290),(5297024,550576),(5298944,550576),(5300224,550576),(5312256,551450),(5316480,552052),(5316608,552074),(5325824,553354),(5334144,554442),(5337216,554844),(5340928,555347),(5343104,555566),(5353600,556909),(5356928,557362),(5358080,557503),(5370752,559100),(5373568,559355),(5375872,559564),(5387136,559564),(5387648,559564),(5394816,559564),(5399680,560234),(5402496,560653),(5412608,562067),(5413376,562144),(5418880,562889),(5427072,563990),(5432576,564696),(5435648,565080),(5440768,565718),(5442304,565897),(5453568,567370),(5453952,567370),(5456000,567599),(5466624,568392),(5472128,568392),(5472384,568392),(5477888,568392),(5479936,568392),(5486976,569103),(5488768,569361),(5493120,569981),(5498240,570682),(5505408,571664),(5506816,571815),(5509248,572143),(5521408,573746),(5521920,573767),(5523584,574025),(5532416,575114),(5533824,575319),(5538048,575845),(5542272,576311),(5547392,577011),(5553536,577309),(5554944,577309),(5561600,577309),(5565184,577309),(5569664,577309),(5576192,578225),(5577216,578362),(5577728,578449),(5587840,579855),(5590656,580221),(5592320,580442),(5597312,581119),(5603584,581942),(5607808,582453),(5609088,582606),(5616128,583558),(5618432,583837),(5619584,583933),(5624064,584556),(5631616,585464),(5633024,585583),(5633408,585710),(5641344,586624),(5643904,586905),(5648512,586944),(5651456,586944),(5658112,586944),(5661952,586944),(5662976,586944),(5669376,587552),(5671040,587806),(5672192,587964),(5677184,588666),(5682176,589356),(5684864,589722),(5693056,590810),(5693312,590826),(5700096,591715),(5701760,591934),(5706240,592483),(5710208,593008),(5711616,593193),(5715456,593666),(5718912,594079),(5721472,594397),(5722112,594507),(5728768,595345),(5731584,595708),(5732224,595723),(5735552,596131),(5743104,596272),(5743872,596272),(5746176,596272),(5751936,596272),(5755136,596272),(5757824,596296),(5762944,597114),(5764480,597343),(5769856,598098),(5773184,598562),(5775104,598818),(5783040,599857),(5786368,600318),(5788160,600543),(5792640,601117),(5801344,602245),(5802368,602336),(5805952,602800),(5811584,603519),(5815296,603952),(5823616,605051),(5830912,605506),(5837696,605506),(5847808,605506),(5851776,606019),(5854336,606404),(5869696,608543),(5886080,610650),(5902848,612753),(5903104,612864)]
def refss71_69 : List (ℕ×ℕ) := [(295,593),(315,593),(594,624),(139,594),(215,594),(247,594),(278,594),(288,594),(300,594),(311,594),(315,594),(595,624),(595,624),(595,624),(595,624),(171,595),(237,595),(243,595),(255,595),(282,595),(291,595),(292,595),(303,595),(314,595),(318,595),(321,595),(596,624),(596,624),(596,624),(170,596),(204,596),(205,596),(246,596),(268,596),(274,596),(282,596),(285,596),(301,596),(305,596),(307,596),(321,596),(323,596),(597,624),(597,624),(597,624),(597,624),(153,597),(184,597),(238,597),(241,597),(258,597),(277,597),(286,597),(291,597),(299,597),(301,597),(315,597),(315,597),(317,597),(598,624),(598,624),(598,624),(598,624),(598,624),(157,598),(177,598),(209,598),(233,598),(257,598),(260,598),(266,598),(289,598),(290,598),(293,598),(305,598),(307,598),(312,598),(316,598),(321,598),(599,624),(599,624),(599,624),(599,624),(599,624),(173,599),(182,599),(187,599),(240,599),(249,599),(254,599),(267,599),(280,599),(287,599),(289,599),(300,599),(303,599),(304,599),(310,599),(318,599),(319,599),(320,599),(327,599),(329,599),(600,624),(600,624),(600,624),(600,624),(600,624),(147,600),(168,600),(180,600),(214,600),(236,600),(246,600),(268,600),(268,600),(282,600),(285,600),(292,600),(298,600),(300,600),(305,600),(309,600),(312,600),(313,600),(320,600),(322,600),(323,600),(326,600),(601,624),(601,624),(601,624),(601,624),(601,624),(19,601),(167,601),(183,601),(218,601),(233,601),(240,601),(263,601),(271,601),(274,601),(283,601),(297,601),(298,601),(303,601),(310,601),(314,601),(323,601),(602,624),(602,624),(602,624),(136,602),(172,602),(251,602),(287,602),(310,602),(311,602)]
theorem s71_69_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job71 s71_69 := by
  exact RowWheel.cap_paid (domain:=HighGrid.p1097.wheel) (ClosedCusp.SumWheel293.capDivisor HighGrid.p1097.wheel (by decide +kernel) caps71_69 refss71_69 (by decide +kernel))
    r context.adm context.deg 230 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job71 s71_69 rfl (by decide +kernel) (by decide +kernel)
theorem paid71 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job71.block.steps, PrimeHeightJob r job71 s := by
  intro s hs
  change s∈[s71_0,s71_1,s71_2,s71_3,s71_4,s71_5,s71_6,s71_7,s71_8,s71_9,s71_10,s71_11,s71_12,s71_13,s71_14,s71_15,s71_16,s71_17,s71_18,s71_19,s71_20,s71_21,s71_22,s71_23,s71_24,s71_25,s71_26,s71_27,s71_28,s71_29,s71_30,s71_31,s71_32,s71_33,s71_34,s71_35,s71_36,s71_37,s71_38,s71_39,s71_40,s71_41,s71_42,s71_43,s71_44,s71_45,s71_46,s71_47,s71_48,s71_49,s71_50,s71_51,s71_52,s71_53,s71_54,s71_55,s71_56,s71_57,s71_58,s71_59,s71_60,s71_61,s71_62,s71_63,s71_64,s71_65,s71_66,s71_67,s71_68,s71_69] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms paid71
end
end ClosedCusp.Simplified293Row228.Point40
