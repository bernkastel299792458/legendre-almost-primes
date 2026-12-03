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
import S8.RealRows.Dyadic237Wheel80
import S8.RealRows.Dyadic237Wheel120
import S8.RealRows.Dyadic237Wheel160
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s76_0 := job76.block.steps[0]'(by decide +kernel)
theorem s76_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_0 := ClosedCusp.Dyadic237.Wheel.B76S0.paid

def s76_1 := job76.block.steps[1]'(by decide +kernel)
theorem s76_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_1 := ClosedCusp.Dyadic237.Wheel.B76S1.paid

def s76_2 := job76.block.steps[2]'(by decide +kernel)
theorem s76_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_2 := ClosedCusp.Dyadic237.Wheel.B76S2.paid

def s76_3 := job76.block.steps[3]'(by decide +kernel)
theorem s76_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_3 := ClosedCusp.Dyadic237.Wheel.B76S3.paid

def s76_4 := job76.block.steps[4]'(by decide +kernel)
theorem s76_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_4 := ClosedCusp.Dyadic237.Wheel.B76S4.paid

def s76_5 := job76.block.steps[5]'(by decide +kernel)
theorem s76_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_5 := ClosedCusp.Dyadic237.Wheel.B76S5.paid

def s76_6 := job76.block.steps[6]'(by decide +kernel)
theorem s76_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_6 := ClosedCusp.Dyadic237.Wheel.B76S6.paid

def s76_7 := job76.block.steps[7]'(by decide +kernel)
theorem s76_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_7 := ClosedCusp.Dyadic237.Wheel.B76S7.paid

def s76_8 := job76.block.steps[8]'(by decide +kernel)
theorem s76_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_8 := ClosedCusp.Dyadic237.Wheel.B76S8.paid

def s76_9 := job76.block.steps[9]'(by decide +kernel)
theorem s76_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_9 := ClosedCusp.Dyadic237.Wheel.B76S9.paid

def s76_10 := job76.block.steps[10]'(by decide +kernel)
theorem s76_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_10 := ClosedCusp.Dyadic237.Wheel.B76S10.paid

def s76_11 := job76.block.steps[11]'(by decide +kernel)
theorem s76_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_11 := ClosedCusp.Dyadic237.Wheel.B76S11.paid

def s76_12 := job76.block.steps[12]'(by decide +kernel)
theorem s76_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_12 := ClosedCusp.Dyadic237.Wheel.B76S12.paid

def s76_13 := job76.block.steps[13]'(by decide +kernel)
theorem s76_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_13 := ClosedCusp.Dyadic237.Wheel.B76S13.paid

def s76_14 := job76.block.steps[14]'(by decide +kernel)
theorem s76_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_14 := ClosedCusp.Dyadic237.Wheel.B76S14.paid

def s76_15 := job76.block.steps[15]'(by decide +kernel)
theorem s76_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_15 := ClosedCusp.Dyadic237.Wheel.B76S15.paid

def s76_16 := job76.block.steps[16]'(by decide +kernel)
theorem s76_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_16 := ClosedCusp.Dyadic237.Wheel.B76S16.paid

def s76_17 := job76.block.steps[17]'(by decide +kernel)
theorem s76_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_17 := ClosedCusp.Dyadic237.Wheel.B76S17.paid

theorem paid76 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job76.block.steps, PrimeHeightJob r job76 s := by
  intro s hs
  change s∈[s76_0,s76_1,s76_2,s76_3,s76_4,s76_5,s76_6,s76_7,s76_8,s76_9,s76_10,s76_11,s76_12,s76_13,s76_14,s76_15,s76_16,s76_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s76_0_paid pe
  · exact s76_1_paid pe
  · exact s76_2_paid pe
  · exact s76_3_paid pe
  · exact s76_4_paid pe
  · exact s76_5_paid pe
  · exact s76_6_paid pe
  · exact s76_7_paid pe
  · exact s76_8_paid pe
  · exact s76_9_paid pe
  · exact s76_10_paid pe
  · exact s76_11_paid pe
  · exact s76_12_paid pe
  · exact s76_13_paid pe
  · exact s76_14_paid pe
  · exact s76_15_paid pe
  · exact s76_16_paid pe
  · exact s76_17_paid pe
#print axioms paid76
def s77_0 := job77.block.steps[0]'(by decide +kernel)
theorem s77_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_0 := ClosedCusp.Dyadic237.Wheel.B77S0.paid

def s77_1 := job77.block.steps[1]'(by decide +kernel)
theorem s77_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_1 := ClosedCusp.Dyadic237.Wheel.B77S1.paid

def s77_2 := job77.block.steps[2]'(by decide +kernel)
theorem s77_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_2 := ClosedCusp.Dyadic237.Wheel.B77S2.paid

def s77_3 := job77.block.steps[3]'(by decide +kernel)
theorem s77_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_3 := ClosedCusp.Dyadic237.Wheel.B77S3.paid

def s77_4 := job77.block.steps[4]'(by decide +kernel)
theorem s77_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_4 := ClosedCusp.Dyadic237.Wheel.B77S4.paid

def s77_5 := job77.block.steps[5]'(by decide +kernel)
theorem s77_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_5 := ClosedCusp.Dyadic237.Wheel.B77S5.paid

def s77_6 := job77.block.steps[6]'(by decide +kernel)
theorem s77_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_6 := ClosedCusp.Dyadic237.Wheel.B77S6.paid

def s77_7 := job77.block.steps[7]'(by decide +kernel)
theorem s77_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_7 := ClosedCusp.Dyadic237.Wheel.B77S7.paid

def s77_8 := job77.block.steps[8]'(by decide +kernel)
theorem s77_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_8 := ClosedCusp.Dyadic237.Wheel.B77S8.paid

def s77_9 := job77.block.steps[9]'(by decide +kernel)
theorem s77_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_9 := ClosedCusp.Dyadic237.Wheel.B77S9.paid

def s77_10 := job77.block.steps[10]'(by decide +kernel)
theorem s77_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_10 := ClosedCusp.Dyadic237.Wheel.B77S10.paid

def s77_11 := job77.block.steps[11]'(by decide +kernel)
theorem s77_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_11 := ClosedCusp.Dyadic237.Wheel.B77S11.paid

def s77_12 := job77.block.steps[12]'(by decide +kernel)
theorem s77_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_12 := ClosedCusp.Dyadic237.Wheel.B77S12.paid

def s77_13 := job77.block.steps[13]'(by decide +kernel)
theorem s77_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_13 := ClosedCusp.Dyadic237.Wheel.B77S13.paid

def s77_14 := job77.block.steps[14]'(by decide +kernel)
theorem s77_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_14 := ClosedCusp.Dyadic237.Wheel.B77S14.paid

def s77_15 := job77.block.steps[15]'(by decide +kernel)
theorem s77_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_15 := ClosedCusp.Dyadic237.Wheel.B77S15.paid

def s77_16 := job77.block.steps[16]'(by decide +kernel)
theorem s77_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_16 := ClosedCusp.Dyadic237.Wheel.B77S16.paid

def s77_17 := job77.block.steps[17]'(by decide +kernel)
theorem s77_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_17 := ClosedCusp.Dyadic237.Wheel.B77S17.paid

theorem paid77 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job77.block.steps, PrimeHeightJob r job77 s := by
  intro s hs
  change s∈[s77_0,s77_1,s77_2,s77_3,s77_4,s77_5,s77_6,s77_7,s77_8,s77_9,s77_10,s77_11,s77_12,s77_13,s77_14,s77_15,s77_16,s77_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s77_0_paid pe
  · exact s77_1_paid pe
  · exact s77_2_paid pe
  · exact s77_3_paid pe
  · exact s77_4_paid pe
  · exact s77_5_paid pe
  · exact s77_6_paid pe
  · exact s77_7_paid pe
  · exact s77_8_paid pe
  · exact s77_9_paid pe
  · exact s77_10_paid pe
  · exact s77_11_paid pe
  · exact s77_12_paid pe
  · exact s77_13_paid pe
  · exact s77_14_paid pe
  · exact s77_15_paid pe
  · exact s77_16_paid pe
  · exact s77_17_paid pe
#print axioms paid77
def s78_0 := job78.block.steps[0]'(by decide +kernel)
def caps78_0 : List (ℕ×ℕ) := [(52950,7317),(53625,7404),(54315,7501),(55080,7588),(55890,7693),(56460,7761),(56835,7805),(57135,7846),(57870,7933),(58650,8038),(59550,8148),(60390,8259),(60690,8295)]
theorem s78_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_0 := ClosedCusp.Dyadic237.Wheel.B78S0.paid

def s78_1 := job78.block.steps[1]'(by decide +kernel)
theorem s78_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_1 := ClosedCusp.Dyadic237.Wheel.B78S1.paid

def s78_2 := job78.block.steps[2]'(by decide +kernel)
theorem s78_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_2 := ClosedCusp.Dyadic237.Wheel.B78S2.paid

def s78_3 := job78.block.steps[3]'(by decide +kernel)
theorem s78_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_3 := ClosedCusp.Dyadic237.Wheel.B78S3.paid

def s78_4 := job78.block.steps[4]'(by decide +kernel)
theorem s78_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_4 := ClosedCusp.Dyadic237.Wheel.B78S4.paid

def s78_5 := job78.block.steps[5]'(by decide +kernel)
theorem s78_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_5 := ClosedCusp.Dyadic237.Wheel.B78S5.paid

def s78_6 := job78.block.steps[6]'(by decide +kernel)
theorem s78_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_6 := ClosedCusp.Dyadic237.Wheel.B78S6.paid

def s78_7 := job78.block.steps[7]'(by decide +kernel)
theorem s78_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_7 := ClosedCusp.Dyadic237.Wheel.B78S7.paid

def s78_8 := job78.block.steps[8]'(by decide +kernel)
theorem s78_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_8 := ClosedCusp.Dyadic237.Wheel.B78S8.paid

def s78_9 := job78.block.steps[9]'(by decide +kernel)
def caps78_9 : List (ℕ×ℕ) := [(37890,5314),(38310,5368),(38810,5430),(39350,5503),(39930,5581),(40570,5662),(41280,5754),(42070,5851),(42950,5964),(43720,6062)]
theorem s78_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_9 := ClosedCusp.Dyadic237.Wheel.B78S9.paid

def s78_10 := job78.block.steps[10]'(by decide +kernel)
def caps78_10 : List (ℕ×ℕ) := [(36930,5187),(37350,5246),(37840,5304),(38360,5374),(38940,5449),(39550,5528),(40220,5617),(41010,5713),(41920,5826),(42600,5923)]
theorem s78_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_10 := ClosedCusp.Dyadic237.Wheel.B78S10.paid

def s78_11 := job78.block.steps[11]'(by decide +kernel)
theorem s78_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_11 := ClosedCusp.Dyadic237.Wheel.B78S11.paid

def s78_12 := job78.block.steps[12]'(by decide +kernel)
theorem s78_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_12 := ClosedCusp.Dyadic237.Wheel.B78S12.paid

def s78_13 := job78.block.steps[13]'(by decide +kernel)
def caps78_13 : List (ℕ×ℕ) := [(32560,4628),(33090,4693),(33710,4767),(34350,4854),(34730,4899),(35110,4949),(35230,4968),(35760,5043),(36350,5119),(36930,5187),(37440,5254)]
theorem s78_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_13 := ClosedCusp.Dyadic237.Wheel.B78S13.paid

def s78_14 := job78.block.steps[14]'(by decide +kernel)
def caps78_14 : List (ℕ×ℕ) := [(31760,4523),(32300,4589),(32900,4666),(33580,4753),(33870,4786),(34230,4836),(34410,4861),(35040,4939),(35640,5031),(36330,5118),(36450,5136)]
theorem s78_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_14 := ClosedCusp.Dyadic237.Wheel.B78S14.paid

def s78_15 := job78.block.steps[15]'(by decide +kernel)
theorem s78_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_15 := ClosedCusp.Dyadic237.Wheel.B78S15.paid

def s78_16 := job78.block.steps[16]'(by decide +kernel)
theorem s78_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_16 := ClosedCusp.Dyadic237.Wheel.B78S16.paid

def s78_17 := job78.block.steps[17]'(by decide +kernel)
def caps78_17 : List (ℕ×ℕ) := [(27800,4005),(28230,4053),(28640,4115),(29090,4176),(29490,4230),(29860,4275),(30070,4299),(30510,4359),(30720,4382),(31210,4445),(31460,4477),(32030,4552)]
theorem s78_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_17 := ClosedCusp.Dyadic237.Wheel.B78S17.paid

def s78_18 := job78.block.steps[18]'(by decide +kernel)
def caps78_18 : List (ℕ×ℕ) := [(27520,3967),(27970,4022),(28440,4087),(28930,4155),(29280,4196),(29300,4199),(29720,4252),(30170,4312),(30720,4382),(31210,4445)]
theorem s78_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_18 := ClosedCusp.Dyadic237.Wheel.B78S18.paid

theorem paid78 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job78.block.steps, PrimeHeightJob r job78 s := by
  intro s hs
  change s∈[s78_0,s78_1,s78_2,s78_3,s78_4,s78_5,s78_6,s78_7,s78_8,s78_9,s78_10,s78_11,s78_12,s78_13,s78_14,s78_15,s78_16,s78_17,s78_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s78_0_paid pe
  · exact s78_1_paid pe
  · exact s78_2_paid pe
  · exact s78_3_paid pe
  · exact s78_4_paid pe
  · exact s78_5_paid pe
  · exact s78_6_paid pe
  · exact s78_7_paid pe
  · exact s78_8_paid pe
  · exact s78_9_paid pe
  · exact s78_10_paid pe
  · exact s78_11_paid pe
  · exact s78_12_paid pe
  · exact s78_13_paid pe
  · exact s78_14_paid pe
  · exact s78_15_paid pe
  · exact s78_16_paid pe
  · exact s78_17_paid pe
  · exact s78_18_paid pe
#print axioms paid78
def s79_0 := job79.block.steps[0]'(by decide +kernel)
def caps79_0 : List (ℕ×ℕ) := [(27220,3925),(27640,3982),(28140,4043),(28630,4113),(28910,4150),(29310,4201),(29780,4260),(30280,4329),(30750,4387)]
theorem s79_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_0 := ClosedCusp.Dyadic237.Wheel.B79S0.paid

def s79_1 := job79.block.steps[1]'(by decide +kernel)
theorem s79_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_1 := ClosedCusp.Dyadic237.Wheel.B79S1.paid

def s79_2 := job79.block.steps[2]'(by decide +kernel)
theorem s79_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_2 := ClosedCusp.Dyadic237.Wheel.B79S2.paid

def s79_3 := job79.block.steps[3]'(by decide +kernel)
def caps79_3 : List (ℕ×ℕ) := [(23964,3412),(24368,3466),(24852,3529),(25344,3600),(25428,3611),(25752,3654),(25772,3656),(26088,3697),(26532,3753),(26948,3805),(27480,3878)]
theorem s79_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_3 := ClosedCusp.Dyadic237.Wheel.B79S3.paid

def s79_4 := job79.block.steps[4]'(by decide +kernel)
def caps79_4 : List (ℕ×ℕ) := [(23280,3329),(23696,3377),(24120,3433),(24632,3499),(24772,3519),(25108,3566),(25484,3618),(25884,3672),(26364,3730),(26688,3774)]
theorem s79_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_4 := ClosedCusp.Dyadic237.Wheel.B79S4.paid

def s79_5 := job79.block.steps[5]'(by decide +kernel)
theorem s79_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_5 := ClosedCusp.Dyadic237.Wheel.B79S5.paid

def s79_6 := job79.block.steps[6]'(by decide +kernel)
theorem s79_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_6 := ClosedCusp.Dyadic237.Wheel.B79S6.paid

def s79_7 := job79.block.steps[7]'(by decide +kernel)
theorem s79_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_7 := ClosedCusp.Dyadic237.Wheel.B79S7.paid

def s79_8 := job79.block.steps[8]'(by decide +kernel)
theorem s79_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_8 := ClosedCusp.Dyadic237.Wheel.B79S8.paid

def s79_9 := job79.block.steps[9]'(by decide +kernel)
theorem s79_9_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_9 := ClosedCusp.Dyadic237.Wheel.B79S9.paid

def s79_10 := job79.block.steps[10]'(by decide +kernel)
theorem s79_10_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_10 := ClosedCusp.Dyadic237.Wheel.B79S10.paid

def s79_11 := job79.block.steps[11]'(by decide +kernel)
theorem s79_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_11 := ClosedCusp.Dyadic237.Wheel.B79S11.paid

def s79_12 := job79.block.steps[12]'(by decide +kernel)
theorem s79_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_12 := ClosedCusp.Dyadic237.Wheel.B79S12.paid

def s79_13 := job79.block.steps[13]'(by decide +kernel)
theorem s79_13_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_13 := ClosedCusp.Dyadic237.Wheel.B79S13.paid

def s79_14 := job79.block.steps[14]'(by decide +kernel)
theorem s79_14_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_14 := ClosedCusp.Dyadic237.Wheel.B79S14.paid

def s79_15 := job79.block.steps[15]'(by decide +kernel)
theorem s79_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_15 := ClosedCusp.Dyadic237.Wheel.B79S15.paid

def s79_16 := job79.block.steps[16]'(by decide +kernel)
theorem s79_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_16 := ClosedCusp.Dyadic237.Wheel.B79S16.paid

def s79_17 := job79.block.steps[17]'(by decide +kernel)
theorem s79_17_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_17 := ClosedCusp.Dyadic237.Wheel.B79S17.paid

theorem paid79 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job79.block.steps, PrimeHeightJob r job79 s := by
  intro s hs
  change s∈[s79_0,s79_1,s79_2,s79_3,s79_4,s79_5,s79_6,s79_7,s79_8,s79_9,s79_10,s79_11,s79_12,s79_13,s79_14,s79_15,s79_16,s79_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s79_0_paid pe
  · exact s79_1_paid pe
  · exact s79_2_paid pe
  · exact s79_3_paid pe
  · exact s79_4_paid pe
  · exact s79_5_paid pe
  · exact s79_6_paid pe
  · exact s79_7_paid pe
  · exact s79_8_paid pe
  · exact s79_9_paid pe
  · exact s79_10_paid pe
  · exact s79_11_paid pe
  · exact s79_12_paid pe
  · exact s79_13_paid pe
  · exact s79_14_paid pe
  · exact s79_15_paid pe
  · exact s79_16_paid pe
  · exact s79_17_paid pe
#print axioms paid79
end
end ClosedCusp.Dyadic237.Exec
