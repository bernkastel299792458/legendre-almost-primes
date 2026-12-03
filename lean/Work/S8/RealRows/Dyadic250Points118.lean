import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S8.RealRows.CommonWheel250All
import Caps67u4
import Caps73u4
import Caps73u1
import CapsGroup97
import Caps67u1
import CapsGroup127
import S8.RealRows.Dyadic250Wheel160
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s118_0 := job118.block.steps[0]'(by decide +kernel)
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := ClosedCusp.Dyadic250.Wheel.B118S0.paid

def s118_1 := job118.block.steps[1]'(by decide +kernel)
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := ClosedCusp.Dyadic250.Wheel.B118S1.paid

def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := ClosedCusp.Dyadic250.Wheel.B118S2.paid

def s118_3 := job118.block.steps[3]'(by decide +kernel)
theorem s118_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_3 := ClosedCusp.Dyadic250.Wheel.B118S3.paid

def s118_4 := job118.block.steps[4]'(by decide +kernel)
theorem s118_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_4 := ClosedCusp.Dyadic250.Wheel.B118S4.paid

theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2,s118_3,s118_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
  · exact s118_3_paid pe
  · exact s118_4_paid pe
#print axioms paid118
def s119_0 := job119.block.steps[0]'(by decide +kernel)
theorem s119_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_0 := ClosedCusp.Dyadic250.Wheel.B119S0.paid

def s119_1 := job119.block.steps[1]'(by decide +kernel)
theorem s119_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_1 := ClosedCusp.Dyadic250.Wheel.B119S1.paid

def s119_2 := job119.block.steps[2]'(by decide +kernel)
theorem s119_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_2 := ClosedCusp.Dyadic250.Wheel.B119S2.paid

def s119_3 := job119.block.steps[3]'(by decide +kernel)
theorem s119_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_3 := ClosedCusp.Dyadic250.Wheel.B119S3.paid

def s119_4 := job119.block.steps[4]'(by decide +kernel)
theorem s119_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_4 := ClosedCusp.Dyadic250.Wheel.B119S4.paid

def s119_5 := job119.block.steps[5]'(by decide +kernel)
theorem s119_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job119 s119_5 := ClosedCusp.Dyadic250.Wheel.B119S5.paid

theorem paid119 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job119.block.steps, PrimeHeightJob r job119 s := by
  intro s hs
  change s∈[s119_0,s119_1,s119_2,s119_3,s119_4,s119_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s119_0_paid pe
  · exact s119_1_paid pe
  · exact s119_2_paid pe
  · exact s119_3_paid pe
  · exact s119_4_paid pe
  · exact s119_5_paid pe
#print axioms paid119
def s120_0 := job120.block.steps[0]'(by decide +kernel)
theorem s120_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_0 := ClosedCusp.Dyadic250.Wheel.B120S0.paid

def s120_1 := job120.block.steps[1]'(by decide +kernel)
theorem s120_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_1 := ClosedCusp.Dyadic250.Wheel.B120S1.paid

def s120_2 := job120.block.steps[2]'(by decide +kernel)
theorem s120_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_2 := ClosedCusp.Dyadic250.Wheel.B120S2.paid

def s120_3 := job120.block.steps[3]'(by decide +kernel)
theorem s120_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_3 := ClosedCusp.Dyadic250.Wheel.B120S3.paid

def s120_4 := job120.block.steps[4]'(by decide +kernel)
def caps120_4 : List (ℕ×ℕ) := [(8020,1247),(8120,1264),(8232,1280),(8372,1298),(8528,1320),(8572,1326),(8684,1340),(8700,1343),(8800,1358),(8912,1376),(9000,1392),(9124,1407),(9264,1427),(9320,1434)]
theorem s120_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job120 s120_4 := ClosedCusp.Dyadic250.Wheel.B120S4.paid

theorem paid120 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job120.block.steps, PrimeHeightJob r job120 s := by
  intro s hs
  change s∈[s120_0,s120_1,s120_2,s120_3,s120_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s120_0_paid pe
  · exact s120_1_paid pe
  · exact s120_2_paid pe
  · exact s120_3_paid pe
  · exact s120_4_paid pe
#print axioms paid120
def s121_0 := job121.block.steps[0]'(by decide +kernel)
def caps121_0 : List (ℕ×ℕ) := [(7992,1244),(8080,1259),(8192,1274),(8320,1291),(8472,1311),(8488,1314),(8536,1322),(8640,1335),(8744,1350),(8856,1367),(8964,1384),(9084,1402)]
theorem s121_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_0 := ClosedCusp.Dyadic250.Wheel.B121S0.paid

def s121_1 := job121.block.steps[1]'(by decide +kernel)
theorem s121_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_1 := ClosedCusp.Dyadic250.Wheel.B121S1.paid

def s121_2 := job121.block.steps[2]'(by decide +kernel)
def caps121_2 : List (ℕ×ℕ) := [(7324,1153),(7364,1160),(7416,1165),(7500,1173),(7608,1188),(7704,1202),(7836,1220),(7860,1224),(7940,1235),(7972,1241),(8020,1247),(8080,1259),(8104,1262),(8152,1269),(8232,1280),(8328,1293),(8444,1308),(8592,1327),(8744,1350),(8820,1360)]
theorem s121_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_2 := ClosedCusp.Dyadic250.Wheel.B121S2.paid

def s121_3 := job121.block.steps[3]'(by decide +kernel)
theorem s121_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_3 := ClosedCusp.Dyadic250.Wheel.B121S3.paid

def s121_4 := job121.block.steps[4]'(by decide +kernel)
theorem s121_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_4 := ClosedCusp.Dyadic250.Wheel.B121S4.paid

def s121_5 := job121.block.steps[5]'(by decide +kernel)
def caps121_5 : List (ℕ×ℕ) := [(6696,1060),(6780,1070),(6872,1083),(6972,1098),(7076,1114),(7132,1124),(7188,1131),(7240,1140),(7300,1148),(7348,1157),(7412,1164),(7504,1175),(7620,1189),(7692,1200)]
theorem s121_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job121 s121_5 := ClosedCusp.Dyadic250.Wheel.B121S5.paid

theorem paid121 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job121.block.steps, PrimeHeightJob r job121 s := by
  intro s hs
  change s∈[s121_0,s121_1,s121_2,s121_3,s121_4,s121_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s121_0_paid pe
  · exact s121_1_paid pe
  · exact s121_2_paid pe
  · exact s121_3_paid pe
  · exact s121_4_paid pe
  · exact s121_5_paid pe
#print axioms paid121
end
end ClosedCusp.Dyadic250.Exec
