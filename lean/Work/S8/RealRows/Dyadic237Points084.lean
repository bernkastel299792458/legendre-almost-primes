import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import Caps67u4
import CapsGroup113
import S8.RealRows.CommonWheel237All
import CapsGroup127
import Caps67u1
import CapsGroup97
import CapsGroup109
import S8.RealRows.Dyadic237Wheel160
import S8.RealRows.Dyadic237Wheel200
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s84_0 := job84.block.steps[0]'(by decide +kernel)
def caps84_0 : List (ℕ×ℕ) := [(7144,1125),(7232,1138),(7288,1147),(7320,1151),(7392,1161),(7488,1171),(7516,1177),(7620,1189),(7692,1200),(7728,1207),(7832,1219),(7896,1229)]
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := ClosedCusp.Dyadic237.Wheel.B84S0.paid

def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(6948,1096),(7012,1106),(7084,1116),(7156,1128),(7236,1139),(7308,1149),(7320,1151),(7340,1156),(7392,1161),(7416,1165),(7460,1167),(7468,1169),(7572,1181),(7672,1198),(7788,1214),(7860,1224)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := ClosedCusp.Dyadic237.Wheel.B84S1.paid

def s84_2 := job84.block.steps[2]'(by decide +kernel)
def caps84_2 : List (ℕ×ℕ) := [(6780,1070),(6864,1082),(6944,1095),(7028,1108),(7112,1121),(7156,1128),(7204,1135),(7260,1142),(7320,1151),(7392,1161),(7492,1172),(7608,1188),(7660,1196)]
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := ClosedCusp.Dyadic237.Wheel.B84S2.paid

def s84_3 := job84.block.steps[3]'(by decide +kernel)
def caps84_3 : List (ℕ×ℕ) := [(6440,1021),(6516,1031),(6584,1044),(6652,1054),(6744,1065),(6772,1069),(6832,1078),(6852,1080),(6880,1086),(6944,1095),(6960,1097),(7008,1105),(7076,1114),(7080,1115),(7152,1127),(7232,1138),(7320,1151),(7416,1165),(7464,1168)]
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := ClosedCusp.Dyadic237.Wheel.B84S3.paid

def s84_4 := job84.block.steps[4]'(by decide +kernel)
def caps84_4 : List (ℕ×ℕ) := [(6096,970),(6136,977),(6180,983),(6220,989),(6276,997),(6336,1006),(6408,1015),(6412,1016),(6440,1021),(6480,1026),(6516,1031),(6556,1037),(6584,1044),(6628,1049),(6640,1051),(6676,1056),(6724,1061),(6736,1063),(6792,1073),(6864,1082),(6936,1093),(7008,1105),(7084,1116)]
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := ClosedCusp.Dyadic237.Wheel.B84S4.paid

def s84_5 := job84.block.steps[5]'(by decide +kernel)
def caps84_5 : List (ℕ×ℕ) := [(6096,961),(6226,977),(6354,997),(6402,1003),(6482,1018),(6570,1031),(6656,1045),(6745,1055)]
theorem s84_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_5 := ClosedCusp.Dyadic237.Wheel.B84S5.paid

theorem paid84 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job84.block.steps, PrimeHeightJob r job84 s := by
  intro s hs
  change s∈[s84_0,s84_1,s84_2,s84_3,s84_4,s84_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s84_0_paid pe
  · exact s84_1_paid pe
  · exact s84_2_paid pe
  · exact s84_3_paid pe
  · exact s84_4_paid pe
  · exact s84_5_paid pe
#print axioms paid84
def s85_0 := job85.block.steps[0]'(by decide +kernel)
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := ClosedCusp.Dyadic237.Wheel.B85S0.paid

def s85_1 := job85.block.steps[1]'(by decide +kernel)
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := ClosedCusp.Dyadic237.Wheel.B85S1.paid

def s85_2 := job85.block.steps[2]'(by decide +kernel)
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := ClosedCusp.Dyadic237.Wheel.B85S2.paid

def s85_3 := job85.block.steps[3]'(by decide +kernel)
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := ClosedCusp.Dyadic237.Wheel.B85S3.paid

def s85_4 := job85.block.steps[4]'(by decide +kernel)
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := ClosedCusp.Dyadic237.Wheel.B85S4.paid

theorem paid85 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job85.block.steps, PrimeHeightJob r job85 s := by
  intro s hs
  change s∈[s85_0,s85_1,s85_2,s85_3,s85_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s85_0_paid pe
  · exact s85_1_paid pe
  · exact s85_2_paid pe
  · exact s85_3_paid pe
  · exact s85_4_paid pe
#print axioms paid85
def s86_0 := job86.block.steps[0]'(by decide +kernel)
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := ClosedCusp.Dyadic237.Wheel.B86S0.paid

def s86_1 := job86.block.steps[1]'(by decide +kernel)
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := ClosedCusp.Dyadic237.Wheel.B86S1.paid

def s86_2 := job86.block.steps[2]'(by decide +kernel)
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := by
  have src := CommonWheel237All.paid (86,2) (by decide +kernel) ActualS8Row237.job86 (ActualS8Row237.job86.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s86_3 := job86.block.steps[3]'(by decide +kernel)
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := by
  have src := CommonWheel237All.paid (86,3) (by decide +kernel) ActualS8Row237.job86 (ActualS8Row237.job86.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s86_4 := job86.block.steps[4]'(by decide +kernel)
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := by
  have src := CommonWheel237All.paid (86,4) (by decide +kernel) ActualS8Row237.job86 (ActualS8Row237.job86.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s86_5 := job86.block.steps[5]'(by decide +kernel)
theorem s86_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_5 := by
  have src := CommonWheel237All.paid (86,5) (by decide +kernel) ActualS8Row237.job86 (ActualS8Row237.job86.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid86 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job86.block.steps, PrimeHeightJob r job86 s := by
  intro s hs
  change s∈[s86_0,s86_1,s86_2,s86_3,s86_4,s86_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s86_0_paid pe
  · exact s86_1_paid pe
  · exact s86_2_paid pe
  · exact s86_3_paid pe
  · exact s86_4_paid pe
  · exact s86_5_paid pe
#print axioms paid86
def s87_0 := job87.block.steps[0]'(by decide +kernel)
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := ClosedCusp.Dyadic237.Wheel.B87S0.paid

def s87_1 := job87.block.steps[1]'(by decide +kernel)
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := ClosedCusp.Dyadic237.Wheel.B87S1.paid

def s87_2 := job87.block.steps[2]'(by decide +kernel)
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := ClosedCusp.Dyadic237.Wheel.B87S2.paid

def s87_3 := job87.block.steps[3]'(by decide +kernel)
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := ClosedCusp.Dyadic237.Wheel.B87S3.paid

def s87_4 := job87.block.steps[4]'(by decide +kernel)
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := ClosedCusp.Dyadic237.Wheel.B87S4.paid

theorem paid87 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job87.block.steps, PrimeHeightJob r job87 s := by
  intro s hs
  change s∈[s87_0,s87_1,s87_2,s87_3,s87_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s87_0_paid pe
  · exact s87_1_paid pe
  · exact s87_2_paid pe
  · exact s87_3_paid pe
  · exact s87_4_paid pe
#print axioms paid87
end
end ClosedCusp.Dyadic237.Exec
