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
import S8.RealRows.Dyadic250Wheel200
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s122_0 := job122.block.steps[0]'(by decide +kernel)
def caps122_0 : List (ℕ×ℕ) := [(6624,1048),(6732,1063),(6852,1080),(6864,1082),(6936,1093),(7024,1107),(7060,1112),(7096,1118),(7132,1124),(7204,1135),(7268,1145),(7288,1147),(7320,1151),(7340,1156),(7392,1161),(7492,1172),(7592,1184)]
theorem s122_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_0 := ClosedCusp.Dyadic250.Wheel.B122S0.paid

def s122_1 := job122.block.steps[1]'(by decide +kernel)
def caps122_1 : List (ℕ×ℕ) := [(6256,993),(6316,1004),(6400,1014),(6480,1026),(6564,1040),(6648,1053),(6652,1054),(6692,1059),(6748,1066),(6760,1068),(6808,1075),(6872,1083),(6936,1093),(6988,1102),(7008,1105),(7084,1116),(7156,1128),(7240,1140),(7324,1153),(7416,1165),(7480,1170)]
theorem s122_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_1 := ClosedCusp.Dyadic250.Wheel.B122S1.paid

def s122_2 := job122.block.steps[2]'(by decide +kernel)
theorem s122_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_2 := ClosedCusp.Dyadic250.Wheel.B122S2.paid

def s122_3 := job122.block.steps[3]'(by decide +kernel)
theorem s122_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_3 := ClosedCusp.Dyadic250.Wheel.B122S3.paid

def s122_4 := job122.block.steps[4]'(by decide +kernel)
theorem s122_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job122 s122_4 := ClosedCusp.Dyadic250.Wheel.B122S4.paid

theorem paid122 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job122.block.steps, PrimeHeightJob r job122 s := by
  intro s hs
  change s∈[s122_0,s122_1,s122_2,s122_3,s122_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s122_0_paid pe
  · exact s122_1_paid pe
  · exact s122_2_paid pe
  · exact s122_3_paid pe
  · exact s122_4_paid pe
#print axioms paid122
def s123_0 := job123.block.steps[0]'(by decide +kernel)
theorem s123_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_0 := ClosedCusp.Dyadic250.Wheel.B123S0.paid

def s123_1 := job123.block.steps[1]'(by decide +kernel)
theorem s123_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_1 := ClosedCusp.Dyadic250.Wheel.B123S1.paid

def s123_2 := job123.block.steps[2]'(by decide +kernel)
theorem s123_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_2 := ClosedCusp.Dyadic250.Wheel.B123S2.paid

def s123_3 := job123.block.steps[3]'(by decide +kernel)
theorem s123_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_3 := ClosedCusp.Dyadic250.Wheel.B123S3.paid

def s123_4 := job123.block.steps[4]'(by decide +kernel)
theorem s123_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_4 := ClosedCusp.Dyadic250.Wheel.B123S4.paid

def s123_5 := job123.block.steps[5]'(by decide +kernel)
theorem s123_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job123 s123_5 := ClosedCusp.Dyadic250.Wheel.B123S5.paid

theorem paid123 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job123.block.steps, PrimeHeightJob r job123 s := by
  intro s hs
  change s∈[s123_0,s123_1,s123_2,s123_3,s123_4,s123_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s123_0_paid pe
  · exact s123_1_paid pe
  · exact s123_2_paid pe
  · exact s123_3_paid pe
  · exact s123_4_paid pe
  · exact s123_5_paid pe
#print axioms paid123
def s124_0 := job124.block.steps[0]'(by decide +kernel)
theorem s124_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_0 := ClosedCusp.Dyadic250.Wheel.B124S0.paid

def s124_1 := job124.block.steps[1]'(by decide +kernel)
theorem s124_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_1 := ClosedCusp.Dyadic250.Wheel.B124S1.paid

def s124_2 := job124.block.steps[2]'(by decide +kernel)
theorem s124_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_2 := ClosedCusp.Dyadic250.Wheel.B124S2.paid

def s124_3 := job124.block.steps[3]'(by decide +kernel)
theorem s124_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_3 := ClosedCusp.Dyadic250.Wheel.B124S3.paid

def s124_4 := job124.block.steps[4]'(by decide +kernel)
theorem s124_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_4 := ClosedCusp.Dyadic250.Wheel.B124S4.paid

def s124_5 := job124.block.steps[5]'(by decide +kernel)
theorem s124_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_5 := ClosedCusp.Dyadic250.Wheel.B124S5.paid

def s124_6 := job124.block.steps[6]'(by decide +kernel)
theorem s124_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_6 := ClosedCusp.Dyadic250.Wheel.B124S6.paid

def s124_7 := job124.block.steps[7]'(by decide +kernel)
theorem s124_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_7 := ClosedCusp.Dyadic250.Wheel.B124S7.paid

def s124_8 := job124.block.steps[8]'(by decide +kernel)
theorem s124_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job124 s124_8 := ClosedCusp.Dyadic250.Wheel.B124S8.paid

theorem paid124 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job124.block.steps, PrimeHeightJob r job124 s := by
  intro s hs
  change s∈[s124_0,s124_1,s124_2,s124_3,s124_4,s124_5,s124_6,s124_7,s124_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s124_0_paid pe
  · exact s124_1_paid pe
  · exact s124_2_paid pe
  · exact s124_3_paid pe
  · exact s124_4_paid pe
  · exact s124_5_paid pe
  · exact s124_6_paid pe
  · exact s124_7_paid pe
  · exact s124_8_paid pe
#print axioms paid124
def s125_0 := job125.block.steps[0]'(by decide +kernel)
theorem s125_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_0 := ClosedCusp.Dyadic250.Wheel.B125S0.paid

def s125_1 := job125.block.steps[1]'(by decide +kernel)
theorem s125_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_1 := ClosedCusp.Dyadic250.Wheel.B125S1.paid

def s125_2 := job125.block.steps[2]'(by decide +kernel)
theorem s125_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_2 := by
  have src := CommonWheel250All.paid (125,2) (by decide +kernel) ActualS8Row250.job125 (ActualS8Row250.job125.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s125_3 := job125.block.steps[3]'(by decide +kernel)
theorem s125_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_3 := ClosedCusp.Dyadic250.Wheel.B125S3.paid

def s125_4 := job125.block.steps[4]'(by decide +kernel)
theorem s125_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_4 := ClosedCusp.Dyadic250.Wheel.B125S4.paid

def s125_5 := job125.block.steps[5]'(by decide +kernel)
theorem s125_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job125 s125_5 := ClosedCusp.Dyadic250.Wheel.B125S5.paid

theorem paid125 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job125.block.steps, PrimeHeightJob r job125 s := by
  intro s hs
  change s∈[s125_0,s125_1,s125_2,s125_3,s125_4,s125_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s125_0_paid pe
  · exact s125_1_paid pe
  · exact s125_2_paid pe
  · exact s125_3_paid pe
  · exact s125_4_paid pe
  · exact s125_5_paid pe
#print axioms paid125
end
end ClosedCusp.Dyadic250.Exec
