import S8.RealRows.Dyadic247Plan
import S8.RealRows.Funded247
import RowWheel
import Caps67u4
import Caps73u4
import Caps67u1
import CapsGroup113
import S8.RealRows.CommonWheel247All
import CapsGroup127
import Caps73u1
import S8.RealRows.Dyadic247Wheel160
import S8.RealRows.Dyadic247Wheel200
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s86_0 := job86.block.steps[0]'(by decide +kernel)
def caps86_0 : List (ℕ×ℕ) := [(7188,1131),(7256,1141),(7320,1151),(7332,1154),(7348,1157),(7404,1163),(7488,1171),(7532,1180),(7580,1183),(7660,1196),(7720,1206),(7772,1210),(7844,1222),(7920,1232)]
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := ClosedCusp.Dyadic247.Wheel.B86S0.paid

def s86_1 := job86.block.steps[1]'(by decide +kernel)
def caps86_1 : List (ℕ×ℕ) := [(6984,1101),(7036,1109),(7088,1117),(7132,1124),(7192,1132),(7260,1142),(7320,1151),(7336,1155),(7352,1158),(7364,1160),(7392,1161),(7428,1166),(7492,1172),(7500,1173),(7504,1175),(7572,1181),(7656,1195),(7728,1207),(7832,1219),(7908,1231)]
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := ClosedCusp.Dyadic247.Wheel.B86S1.paid

def s86_2 := job86.block.steps[2]'(by decide +kernel)
def caps86_2 : List (ℕ×ℕ) := [(6628,1049),(6676,1056),(6744,1065),(6812,1076),(6880,1086),(6960,1097),(7004,1104),(7044,1110),(7088,1117),(7132,1124),(7188,1131),(7232,1138),(7240,1140),(7300,1148),(7308,1149),(7348,1157),(7416,1165),(7512,1176),(7628,1191),(7692,1200)]
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := ClosedCusp.Dyadic247.Wheel.B86S2.paid

def s86_3 := job86.block.steps[3]'(by decide +kernel)
def caps86_3 : List (ℕ×ℕ) := [(6284,999),(6348,1007),(6416,1017),(6484,1028),(6556,1037),(6584,1044),(6628,1049),(6636,1050),(6676,1056),(6736,1063),(6792,1073),(6844,1079),(6864,1082),(6928,1092),(6936,1093),(7008,1105),(7084,1116),(7156,1128),(7240,1140),(7284,1146)]
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := ClosedCusp.Dyadic247.Wheel.B86S3.paid

def s86_4 := job86.block.steps[4]'(by decide +kernel)
def caps86_4 : List (ℕ×ℕ) := [(6172,969),(6284,988),(6424,1007),(6478,1015),(6560,1029),(6561,1030),(6620,1037),(6740,1054),(6851,1073),(6901,1081)]
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := ClosedCusp.Dyadic247.Wheel.B86S4.paid

def s86_5 := job86.block.steps[5]'(by decide +kernel)
def caps86_5 : List (ℕ×ℕ) := [(6096,961),(6226,977),(6354,997),(6402,1003),(6482,1018),(6570,1031),(6656,1045),(6713,1051)]
theorem s86_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_5 := ClosedCusp.Dyadic247.Wheel.B86S5.paid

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
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := ClosedCusp.Dyadic247.Wheel.B87S0.paid

def s87_1 := job87.block.steps[1]'(by decide +kernel)
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := ClosedCusp.Dyadic247.Wheel.B87S1.paid

def s87_2 := job87.block.steps[2]'(by decide +kernel)
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := ClosedCusp.Dyadic247.Wheel.B87S2.paid

def s87_3 := job87.block.steps[3]'(by decide +kernel)
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := ClosedCusp.Dyadic247.Wheel.B87S3.paid

def s87_4 := job87.block.steps[4]'(by decide +kernel)
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := ClosedCusp.Dyadic247.Wheel.B87S4.paid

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
def s88_0 := job88.block.steps[0]'(by decide +kernel)
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := ClosedCusp.Dyadic247.Wheel.B88S0.paid

def s88_1 := job88.block.steps[1]'(by decide +kernel)
theorem s88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := ClosedCusp.Dyadic247.Wheel.B88S1.paid

def s88_2 := job88.block.steps[2]'(by decide +kernel)
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := by
  have src := CommonWheel247All.paid (88,2) (by decide +kernel) ActualS8Row247.job88 (ActualS8Row247.job88.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s88_3 := job88.block.steps[3]'(by decide +kernel)
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := by
  have src := CommonWheel247All.paid (88,3) (by decide +kernel) ActualS8Row247.job88 (ActualS8Row247.job88.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s88_4 := job88.block.steps[4]'(by decide +kernel)
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := by
  have src := CommonWheel247All.paid (88,4) (by decide +kernel) ActualS8Row247.job88 (ActualS8Row247.job88.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s88_5 := job88.block.steps[5]'(by decide +kernel)
theorem s88_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_5 := by
  have src := CommonWheel247All.paid (88,5) (by decide +kernel) ActualS8Row247.job88 (ActualS8Row247.job88.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid88 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job88.block.steps, PrimeHeightJob r job88 s := by
  intro s hs
  change s∈[s88_0,s88_1,s88_2,s88_3,s88_4,s88_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s88_0_paid pe
  · exact s88_1_paid pe
  · exact s88_2_paid pe
  · exact s88_3_paid pe
  · exact s88_4_paid pe
  · exact s88_5_paid pe
#print axioms paid88
def s89_0 := job89.block.steps[0]'(by decide +kernel)
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := by
  have src := CommonWheel247All.paid (89,0) (by decide +kernel) ActualS8Row247.job89 (ActualS8Row247.job89.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s89_1 := job89.block.steps[1]'(by decide +kernel)
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := ClosedCusp.Dyadic247.Wheel.B89S1.paid

def s89_2 := job89.block.steps[2]'(by decide +kernel)
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := ClosedCusp.Dyadic247.Wheel.B89S2.paid

def s89_3 := job89.block.steps[3]'(by decide +kernel)
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := ClosedCusp.Dyadic247.Wheel.B89S3.paid

def s89_4 := job89.block.steps[4]'(by decide +kernel)
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := ClosedCusp.Dyadic247.Wheel.B89S4.paid

def s89_5 := job89.block.steps[5]'(by decide +kernel)
theorem s89_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := ClosedCusp.Dyadic247.Wheel.B89S5.paid

def s89_6 := job89.block.steps[6]'(by decide +kernel)
theorem s89_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_6 := ClosedCusp.Dyadic247.Wheel.B89S6.paid

def s89_7 := job89.block.steps[7]'(by decide +kernel)
theorem s89_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_7 := by
  have src := CommonWheel247All.paid (89,7) (by decide +kernel) ActualS8Row247.job89 (ActualS8Row247.job89.block.steps[7]'(by decide +kernel)) rfl rfl
  exact src
def s89_8 := job89.block.steps[8]'(by decide +kernel)
theorem s89_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_8 := by
  have src := CommonWheel247All.paid (89,8) (by decide +kernel) ActualS8Row247.job89 (ActualS8Row247.job89.block.steps[8]'(by decide +kernel)) rfl rfl
  exact src
theorem paid89 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job89.block.steps, PrimeHeightJob r job89 s := by
  intro s hs
  change s∈[s89_0,s89_1,s89_2,s89_3,s89_4,s89_5,s89_6,s89_7,s89_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s89_0_paid pe
  · exact s89_1_paid pe
  · exact s89_2_paid pe
  · exact s89_3_paid pe
  · exact s89_4_paid pe
  · exact s89_5_paid pe
  · exact s89_6_paid pe
  · exact s89_7_paid pe
  · exact s89_8_paid pe
#print axioms paid89
end
end ClosedCusp.Dyadic247.Exec
