import S8.RealRows.Dyadic236Plan
import S8.RealRows.Funded236
import RowWheel
import CapsGroup113
import Caps67u4
import Caps73u1
import S8.RealRows.CommonWheel236All
import Caps67u1
import CapsGroup97
import CapsGroup109
import CapsGroup127
import S8.RealRows.Dyadic236Wheel160
import S8.RealRows.Dyadic236Wheel200
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s83_0 := job83.block.steps[0]'(by decide +kernel)
def caps83_0 : List (ℕ×ℕ) := [(7984,1242),(8024,1249),(8060,1255),(8080,1259),(8120,1264),(8172,1270),(8220,1278),(8260,1285),(8324,1292),(8392,1301)]
theorem s83_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_0 := ClosedCusp.Dyadic236.Wheel.B83S0.paid

def s83_1 := job83.block.steps[1]'(by decide +kernel)
def caps83_1 : List (ℕ×ℕ) := [(7776,1211),(7804,1217),(7844,1222),(7888,1228),(7940,1235),(7972,1241),(8020,1247),(8064,1255),(8104,1262),(8152,1269),(8204,1276),(8240,1282)]
theorem s83_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_1 := ClosedCusp.Dyadic236.Wheel.B83S1.paid

def s83_2 := job83.block.steps[2]'(by decide +kernel)
def caps83_2 : List (ℕ×ℕ) := [(7592,1184),(7628,1191),(7668,1197),(7704,1202),(7720,1206),(7760,1209),(7800,1215),(7828,1218),(7840,1221),(7888,1228),(7940,1235),(7988,1243),(8040,1251)]
theorem s83_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_2 := ClosedCusp.Dyadic236.Wheel.B83S2.paid

def s83_3 := job83.block.steps[3]'(by decide +kernel)
def caps83_3 : List (ℕ×ℕ) := [(7312,1150),(7500,1173),(7704,1202),(7832,1219)]
theorem s83_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_3 := ClosedCusp.Dyadic236.Wheel.B83S3.paid

def s83_4 := job83.block.steps[4]'(by decide +kernel)
def caps83_4 : List (ℕ×ℕ) := [(6872,1083),(6888,1087),(6908,1090),(6936,1093),(6960,1097),(6984,1101),(7008,1105),(7036,1109),(7072,1113),(7104,1119),(7132,1124),(7156,1128),(7192,1132),(7232,1138),(7264,1143),(7308,1149),(7340,1156),(7392,1161),(7444,1167)]
theorem s83_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job83 s83_4 := ClosedCusp.Dyadic236.Wheel.B83S4.paid

theorem paid83 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job83.block.steps, PrimeHeightJob r job83 s := by
  intro s hs
  change s∈[s83_0,s83_1,s83_2,s83_3,s83_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s83_0_paid pe
  · exact s83_1_paid pe
  · exact s83_2_paid pe
  · exact s83_3_paid pe
  · exact s83_4_paid pe
#print axioms paid83
def s84_0 := job84.block.steps[0]'(by decide +kernel)
def caps84_0 : List (ℕ×ℕ) := [(6852,1080),(6876,1084),(6908,1090),(6944,1095),(6960,1097),(6972,1098),(6984,1101),(7008,1105),(7036,1109),(7072,1113),(7096,1118)]
theorem s84_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_0 := ClosedCusp.Dyadic236.Wheel.B84S0.paid

def s84_1 := job84.block.steps[1]'(by decide +kernel)
def caps84_1 : List (ℕ×ℕ) := [(6668,1055),(6692,1059),(6736,1063),(6780,1070),(6788,1072),(6812,1076),(6820,1077),(6852,1080),(6876,1084),(6908,1090),(6928,1092),(6944,1095),(6984,1101),(7024,1107),(7072,1113)]
theorem s84_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_1 := ClosedCusp.Dyadic236.Wheel.B84S1.paid

def s84_2 := job84.block.steps[2]'(by decide +kernel)
def caps84_2 : List (ℕ×ℕ) := [(6534,1025),(6582,1033),(6640,1040),(6723,1052),(6792,1063),(6852,1073),(6929,1084)]
theorem s84_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_2 := ClosedCusp.Dyadic236.Wheel.B84S2.paid

def s84_3 := job84.block.steps[3]'(by decide +kernel)
def caps84_3 : List (ℕ×ℕ) := [(6231,979),(6308,990),(6372,1000),(6472,1014),(6534,1025),(6640,1040),(6723,1052)]
theorem s84_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_3 := ClosedCusp.Dyadic236.Wheel.B84S3.paid

def s84_4 := job84.block.steps[4]'(by decide +kernel)
theorem s84_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_4 := by
  have src := CommonWheel236All.paid (84,4) (by decide +kernel) ActualS8Row236.job84 (ActualS8Row236.job84.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s84_5 := job84.block.steps[5]'(by decide +kernel)
theorem s84_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job84 s84_5 := by
  have src := CommonWheel236All.paid (84,5) (by decide +kernel) ActualS8Row236.job84 (ActualS8Row236.job84.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s85_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_0 := by
  have src := CommonWheel236All.paid (85,0) (by decide +kernel) ActualS8Row236.job85 (ActualS8Row236.job85.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s85_1 := job85.block.steps[1]'(by decide +kernel)
theorem s85_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_1 := by
  have src := CommonWheel236All.paid (85,1) (by decide +kernel) ActualS8Row236.job85 (ActualS8Row236.job85.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s85_2 := job85.block.steps[2]'(by decide +kernel)
theorem s85_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_2 := by
  have src := CommonWheel236All.paid (85,2) (by decide +kernel) ActualS8Row236.job85 (ActualS8Row236.job85.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s85_3 := job85.block.steps[3]'(by decide +kernel)
theorem s85_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_3 := by
  have src := CommonWheel236All.paid (85,3) (by decide +kernel) ActualS8Row236.job85 (ActualS8Row236.job85.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s85_4 := job85.block.steps[4]'(by decide +kernel)
theorem s85_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job85 s85_4 := by
  have src := CommonWheel236All.paid (85,4) (by decide +kernel) ActualS8Row236.job85 (ActualS8Row236.job85.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := by
  have src := CommonWheel236All.paid (86,0) (by decide +kernel) ActualS8Row236.job86 (ActualS8Row236.job86.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s86_1 := job86.block.steps[1]'(by decide +kernel)
def caps86_1 : List (ℕ×ℕ) := [(4802,776),(4846,782),(4899,789),(4958,798),(5026,808),(5064,813)]
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := ClosedCusp.Dyadic236.Wheel.B86S1.paid

def s86_2 := job86.block.steps[2]'(by decide +kernel)
def caps86_2 : List (ℕ×ℕ) := [(4580,740),(4640,749),(4710,758),(4770,770),(4838,780),(4908,791),(4946,795)]
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := ClosedCusp.Dyadic236.Wheel.B86S2.paid

def s86_3 := job86.block.steps[3]'(by decide +kernel)
def caps86_3 : List (ℕ×ℕ) := [(4356,706),(4412,715),(4451,724),(4500,730),(4566,738),(4640,749),(4686,756)]
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := ClosedCusp.Dyadic236.Wheel.B86S3.paid

def s86_4 := job86.block.steps[4]'(by decide +kernel)
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := by
  have src := CommonWheel236All.paid (86,4) (by decide +kernel) ActualS8Row236.job86 (ActualS8Row236.job86.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s86_5 := job86.block.steps[5]'(by decide +kernel)
theorem s86_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_5 := by
  have src := CommonWheel236All.paid (86,5) (by decide +kernel) ActualS8Row236.job86 (ActualS8Row236.job86.block.steps[5]'(by decide +kernel)) rfl rfl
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
end
end ClosedCusp.Dyadic236.Exec
