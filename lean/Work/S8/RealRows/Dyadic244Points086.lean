import S8.RealRows.Dyadic244Plan
import S8.RealRows.Funded244
import RowWheel
import Caps67u4
import CapsGroup127
import S8.RealRows.CommonWheel244All
import Caps73u1
import Caps67u1
import CapsGroup97
import S8.RealRows.Dyadic244Wheel160
import S8.RealRows.Dyadic244Wheel200
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s86_0 := job86.block.steps[0]'(by decide +kernel)
def caps86_0 : List (ℕ×ℕ) := [(6484,1028),(6556,1037),(6624,1048),(6692,1059),(6780,1070),(6788,1072),(6812,1076),(6872,1083),(6928,1092),(6980,1100),(7036,1109),(7096,1118),(7148,1126)]
theorem s86_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_0 := ClosedCusp.Dyadic244.Wheel.B86S0.paid

def s86_1 := job86.block.steps[1]'(by decide +kernel)
def caps86_1 : List (ℕ×ℕ) := [(6312,1003),(6380,1011),(6448,1022),(6520,1033),(6588,1045),(6636,1050),(6676,1056),(6736,1063),(6772,1069),(6792,1073),(6864,1082),(6936,1093),(7008,1105),(7084,1116),(7132,1124)]
theorem s86_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_1 := ClosedCusp.Dyadic244.Wheel.B86S1.paid

def s86_2 := job86.block.steps[2]'(by decide +kernel)
def caps86_2 : List (ℕ×ℕ) := [(6004,956),(6060,967),(6128,976),(6216,988),(6300,1001),(6352,1008),(6408,1015),(6480,1026),(6520,1033),(6556,1037),(6592,1046),(6636,1050),(6736,1063),(6844,1079),(6944,1095)]
theorem s86_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_2 := ClosedCusp.Dyadic244.Wheel.B86S2.paid

def s86_3 := job86.block.steps[3]'(by decide +kernel)
theorem s86_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_3 := ClosedCusp.Dyadic244.Wheel.B86S3.paid

def s86_4 := job86.block.steps[4]'(by decide +kernel)
theorem s86_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_4 := ClosedCusp.Dyadic244.Wheel.B86S4.paid

def s86_5 := job86.block.steps[5]'(by decide +kernel)
theorem s86_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job86 s86_5 := ClosedCusp.Dyadic244.Wheel.B86S5.paid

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
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := ClosedCusp.Dyadic244.Wheel.B87S0.paid

def s87_1 := job87.block.steps[1]'(by decide +kernel)
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := ClosedCusp.Dyadic244.Wheel.B87S1.paid

def s87_2 := job87.block.steps[2]'(by decide +kernel)
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := ClosedCusp.Dyadic244.Wheel.B87S2.paid

def s87_3 := job87.block.steps[3]'(by decide +kernel)
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := by
  have src := CommonWheel244All.paid (87,3) (by decide +kernel) ActualS8Row244.job87 (ActualS8Row244.job87.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s87_4 := job87.block.steps[4]'(by decide +kernel)
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := ClosedCusp.Dyadic244.Wheel.B87S4.paid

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
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := ClosedCusp.Dyadic244.Wheel.B88S0.paid

def s88_1 := job88.block.steps[1]'(by decide +kernel)
theorem s88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := by
  have src := CommonWheel244All.paid (88,1) (by decide +kernel) ActualS8Row244.job88 (ActualS8Row244.job88.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s88_2 := job88.block.steps[2]'(by decide +kernel)
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := by
  have src := CommonWheel244All.paid (88,2) (by decide +kernel) ActualS8Row244.job88 (ActualS8Row244.job88.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s88_3 := job88.block.steps[3]'(by decide +kernel)
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := ClosedCusp.Dyadic244.Wheel.B88S3.paid

def s88_4 := job88.block.steps[4]'(by decide +kernel)
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := ClosedCusp.Dyadic244.Wheel.B88S4.paid

def s88_5 := job88.block.steps[5]'(by decide +kernel)
theorem s88_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_5 := ClosedCusp.Dyadic244.Wheel.B88S5.paid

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
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := ClosedCusp.Dyadic244.Wheel.B89S0.paid

def s89_1 := job89.block.steps[1]'(by decide +kernel)
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := ClosedCusp.Dyadic244.Wheel.B89S1.paid

def s89_2 := job89.block.steps[2]'(by decide +kernel)
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := ClosedCusp.Dyadic244.Wheel.B89S2.paid

def s89_3 := job89.block.steps[3]'(by decide +kernel)
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := ClosedCusp.Dyadic244.Wheel.B89S3.paid

def s89_4 := job89.block.steps[4]'(by decide +kernel)
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := by
  have src := CommonWheel244All.paid (89,4) (by decide +kernel) ActualS8Row244.job89 (ActualS8Row244.job89.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s89_5 := job89.block.steps[5]'(by decide +kernel)
theorem s89_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := by
  have src := CommonWheel244All.paid (89,5) (by decide +kernel) ActualS8Row244.job89 (ActualS8Row244.job89.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
def s89_6 := job89.block.steps[6]'(by decide +kernel)
theorem s89_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_6 := by
  have src := CommonWheel244All.paid (89,6) (by decide +kernel) ActualS8Row244.job89 (ActualS8Row244.job89.block.steps[6]'(by decide +kernel)) rfl rfl
  exact src
def s89_7 := job89.block.steps[7]'(by decide +kernel)
theorem s89_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_7 := by
  have src := CommonWheel244All.paid (89,7) (by decide +kernel) ActualS8Row244.job89 (ActualS8Row244.job89.block.steps[7]'(by decide +kernel)) rfl rfl
  exact src
def s89_8 := job89.block.steps[8]'(by decide +kernel)
theorem s89_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_8 := ClosedCusp.Dyadic244.Wheel.B89S8.paid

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
end ClosedCusp.Dyadic244.Exec
