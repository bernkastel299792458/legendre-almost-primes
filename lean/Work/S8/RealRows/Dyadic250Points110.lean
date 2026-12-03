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
import S8.RealRows.Dyadic250Wheel40
import S8.RealRows.Dyadic250Wheel80
import S8.RealRows.Dyadic250Wheel120
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s110_0 := job110.block.steps[0]'(by decide +kernel)
theorem s110_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_0 := ClosedCusp.Dyadic250.Wheel.B110S0.paid

def s110_1 := job110.block.steps[1]'(by decide +kernel)
theorem s110_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_1 := ClosedCusp.Dyadic250.Wheel.B110S1.paid

def s110_2 := job110.block.steps[2]'(by decide +kernel)
theorem s110_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_2 := ClosedCusp.Dyadic250.Wheel.B110S2.paid

def s110_3 := job110.block.steps[3]'(by decide +kernel)
theorem s110_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_3 := ClosedCusp.Dyadic250.Wheel.B110S3.paid

def s110_4 := job110.block.steps[4]'(by decide +kernel)
theorem s110_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_4 := ClosedCusp.Dyadic250.Wheel.B110S4.paid

def s110_5 := job110.block.steps[5]'(by decide +kernel)
theorem s110_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_5 := ClosedCusp.Dyadic250.Wheel.B110S5.paid

def s110_6 := job110.block.steps[6]'(by decide +kernel)
theorem s110_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_6 := ClosedCusp.Dyadic250.Wheel.B110S6.paid

def s110_7 := job110.block.steps[7]'(by decide +kernel)
theorem s110_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_7 := ClosedCusp.Dyadic250.Wheel.B110S7.paid

def s110_8 := job110.block.steps[8]'(by decide +kernel)
theorem s110_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_8 := ClosedCusp.Dyadic250.Wheel.B110S8.paid

def s110_9 := job110.block.steps[9]'(by decide +kernel)
theorem s110_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_9 := ClosedCusp.Dyadic250.Wheel.B110S9.paid

def s110_10 := job110.block.steps[10]'(by decide +kernel)
theorem s110_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_10 := ClosedCusp.Dyadic250.Wheel.B110S10.paid

def s110_11 := job110.block.steps[11]'(by decide +kernel)
theorem s110_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_11 := ClosedCusp.Dyadic250.Wheel.B110S11.paid

def s110_12 := job110.block.steps[12]'(by decide +kernel)
theorem s110_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_12 := ClosedCusp.Dyadic250.Wheel.B110S12.paid

def s110_13 := job110.block.steps[13]'(by decide +kernel)
theorem s110_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_13 := ClosedCusp.Dyadic250.Wheel.B110S13.paid

def s110_14 := job110.block.steps[14]'(by decide +kernel)
theorem s110_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_14 := ClosedCusp.Dyadic250.Wheel.B110S14.paid

def s110_15 := job110.block.steps[15]'(by decide +kernel)
theorem s110_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_15 := ClosedCusp.Dyadic250.Wheel.B110S15.paid

def s110_16 := job110.block.steps[16]'(by decide +kernel)
theorem s110_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_16 := ClosedCusp.Dyadic250.Wheel.B110S16.paid

def s110_17 := job110.block.steps[17]'(by decide +kernel)
theorem s110_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_17 := ClosedCusp.Dyadic250.Wheel.B110S17.paid

def s110_18 := job110.block.steps[18]'(by decide +kernel)
theorem s110_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_18 := ClosedCusp.Dyadic250.Wheel.B110S18.paid

theorem paid110 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job110.block.steps, PrimeHeightJob r job110 s := by
  intro s hs
  change s∈[s110_0,s110_1,s110_2,s110_3,s110_4,s110_5,s110_6,s110_7,s110_8,s110_9,s110_10,s110_11,s110_12,s110_13,s110_14,s110_15,s110_16,s110_17,s110_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s110_0_paid pe
  · exact s110_1_paid pe
  · exact s110_2_paid pe
  · exact s110_3_paid pe
  · exact s110_4_paid pe
  · exact s110_5_paid pe
  · exact s110_6_paid pe
  · exact s110_7_paid pe
  · exact s110_8_paid pe
  · exact s110_9_paid pe
  · exact s110_10_paid pe
  · exact s110_11_paid pe
  · exact s110_12_paid pe
  · exact s110_13_paid pe
  · exact s110_14_paid pe
  · exact s110_15_paid pe
  · exact s110_16_paid pe
  · exact s110_17_paid pe
  · exact s110_18_paid pe
#print axioms paid110
def s111_0 := job111.block.steps[0]'(by decide +kernel)
theorem s111_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 := ClosedCusp.Dyadic250.Wheel.B111S0.paid

def s111_1 := job111.block.steps[1]'(by decide +kernel)
theorem s111_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 := ClosedCusp.Dyadic250.Wheel.B111S1.paid

def s111_2 := job111.block.steps[2]'(by decide +kernel)
theorem s111_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 := ClosedCusp.Dyadic250.Wheel.B111S2.paid

def s111_3 := job111.block.steps[3]'(by decide +kernel)
theorem s111_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 := ClosedCusp.Dyadic250.Wheel.B111S3.paid

def s111_4 := job111.block.steps[4]'(by decide +kernel)
theorem s111_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 := ClosedCusp.Dyadic250.Wheel.B111S4.paid

def s111_5 := job111.block.steps[5]'(by decide +kernel)
theorem s111_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_5 := ClosedCusp.Dyadic250.Wheel.B111S5.paid

def s111_6 := job111.block.steps[6]'(by decide +kernel)
theorem s111_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_6 := ClosedCusp.Dyadic250.Wheel.B111S6.paid

def s111_7 := job111.block.steps[7]'(by decide +kernel)
theorem s111_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_7 := ClosedCusp.Dyadic250.Wheel.B111S7.paid

def s111_8 := job111.block.steps[8]'(by decide +kernel)
theorem s111_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_8 := ClosedCusp.Dyadic250.Wheel.B111S8.paid

def s111_9 := job111.block.steps[9]'(by decide +kernel)
theorem s111_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_9 := ClosedCusp.Dyadic250.Wheel.B111S9.paid

def s111_10 := job111.block.steps[10]'(by decide +kernel)
theorem s111_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_10 := ClosedCusp.Dyadic250.Wheel.B111S10.paid

def s111_11 := job111.block.steps[11]'(by decide +kernel)
theorem s111_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_11 := ClosedCusp.Dyadic250.Wheel.B111S11.paid

def s111_12 := job111.block.steps[12]'(by decide +kernel)
theorem s111_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_12 := ClosedCusp.Dyadic250.Wheel.B111S12.paid

def s111_13 := job111.block.steps[13]'(by decide +kernel)
theorem s111_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_13 := ClosedCusp.Dyadic250.Wheel.B111S13.paid

def s111_14 := job111.block.steps[14]'(by decide +kernel)
theorem s111_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_14 := ClosedCusp.Dyadic250.Wheel.B111S14.paid

def s111_15 := job111.block.steps[15]'(by decide +kernel)
theorem s111_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_15 := ClosedCusp.Dyadic250.Wheel.B111S15.paid

def s111_16 := job111.block.steps[16]'(by decide +kernel)
theorem s111_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_16 := ClosedCusp.Dyadic250.Wheel.B111S16.paid

def s111_17 := job111.block.steps[17]'(by decide +kernel)
theorem s111_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_17 := ClosedCusp.Dyadic250.Wheel.B111S17.paid

theorem paid111 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job111.block.steps, PrimeHeightJob r job111 s := by
  intro s hs
  change s∈[s111_0,s111_1,s111_2,s111_3,s111_4,s111_5,s111_6,s111_7,s111_8,s111_9,s111_10,s111_11,s111_12,s111_13,s111_14,s111_15,s111_16,s111_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s111_0_paid pe
  · exact s111_1_paid pe
  · exact s111_2_paid pe
  · exact s111_3_paid pe
  · exact s111_4_paid pe
  · exact s111_5_paid pe
  · exact s111_6_paid pe
  · exact s111_7_paid pe
  · exact s111_8_paid pe
  · exact s111_9_paid pe
  · exact s111_10_paid pe
  · exact s111_11_paid pe
  · exact s111_12_paid pe
  · exact s111_13_paid pe
  · exact s111_14_paid pe
  · exact s111_15_paid pe
  · exact s111_16_paid pe
  · exact s111_17_paid pe
#print axioms paid111
def s112_0 := job112.block.steps[0]'(by decide +kernel)
theorem s112_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := ClosedCusp.Dyadic250.Wheel.B112S0.paid

def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := ClosedCusp.Dyadic250.Wheel.B112S1.paid

def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := ClosedCusp.Dyadic250.Wheel.B112S2.paid

def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := ClosedCusp.Dyadic250.Wheel.B112S3.paid

def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := ClosedCusp.Dyadic250.Wheel.B112S4.paid

def s112_5 := job112.block.steps[5]'(by decide +kernel)
theorem s112_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_5 := ClosedCusp.Dyadic250.Wheel.B112S5.paid

def s112_6 := job112.block.steps[6]'(by decide +kernel)
theorem s112_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_6 := ClosedCusp.Dyadic250.Wheel.B112S6.paid

def s112_7 := job112.block.steps[7]'(by decide +kernel)
theorem s112_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_7 := ClosedCusp.Dyadic250.Wheel.B112S7.paid

def s112_8 := job112.block.steps[8]'(by decide +kernel)
theorem s112_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_8 := ClosedCusp.Dyadic250.Wheel.B112S8.paid

def s112_9 := job112.block.steps[9]'(by decide +kernel)
theorem s112_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_9 := ClosedCusp.Dyadic250.Wheel.B112S9.paid

def s112_10 := job112.block.steps[10]'(by decide +kernel)
theorem s112_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_10 := ClosedCusp.Dyadic250.Wheel.B112S10.paid

def s112_11 := job112.block.steps[11]'(by decide +kernel)
theorem s112_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_11 := ClosedCusp.Dyadic250.Wheel.B112S11.paid

def s112_12 := job112.block.steps[12]'(by decide +kernel)
theorem s112_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_12 := ClosedCusp.Dyadic250.Wheel.B112S12.paid

def s112_13 := job112.block.steps[13]'(by decide +kernel)
theorem s112_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_13 := ClosedCusp.Dyadic250.Wheel.B112S13.paid

def s112_14 := job112.block.steps[14]'(by decide +kernel)
theorem s112_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_14 := ClosedCusp.Dyadic250.Wheel.B112S14.paid

def s112_15 := job112.block.steps[15]'(by decide +kernel)
theorem s112_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_15 := ClosedCusp.Dyadic250.Wheel.B112S15.paid

def s112_16 := job112.block.steps[16]'(by decide +kernel)
theorem s112_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_16 := ClosedCusp.Dyadic250.Wheel.B112S16.paid

def s112_17 := job112.block.steps[17]'(by decide +kernel)
theorem s112_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_17 := ClosedCusp.Dyadic250.Wheel.B112S17.paid

theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4,s112_5,s112_6,s112_7,s112_8,s112_9,s112_10,s112_11,s112_12,s112_13,s112_14,s112_15,s112_16,s112_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
  · exact s112_5_paid pe
  · exact s112_6_paid pe
  · exact s112_7_paid pe
  · exact s112_8_paid pe
  · exact s112_9_paid pe
  · exact s112_10_paid pe
  · exact s112_11_paid pe
  · exact s112_12_paid pe
  · exact s112_13_paid pe
  · exact s112_14_paid pe
  · exact s112_15_paid pe
  · exact s112_16_paid pe
  · exact s112_17_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
theorem s113_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 := ClosedCusp.Dyadic250.Wheel.B113S0.paid

def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := ClosedCusp.Dyadic250.Wheel.B113S1.paid

def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := ClosedCusp.Dyadic250.Wheel.B113S2.paid

def s113_3 := job113.block.steps[3]'(by decide +kernel)
theorem s113_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := ClosedCusp.Dyadic250.Wheel.B113S3.paid

def s113_4 := job113.block.steps[4]'(by decide +kernel)
theorem s113_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := ClosedCusp.Dyadic250.Wheel.B113S4.paid

def s113_5 := job113.block.steps[5]'(by decide +kernel)
theorem s113_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_5 := ClosedCusp.Dyadic250.Wheel.B113S5.paid

def s113_6 := job113.block.steps[6]'(by decide +kernel)
theorem s113_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_6 := ClosedCusp.Dyadic250.Wheel.B113S6.paid

def s113_7 := job113.block.steps[7]'(by decide +kernel)
theorem s113_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_7 := ClosedCusp.Dyadic250.Wheel.B113S7.paid

def s113_8 := job113.block.steps[8]'(by decide +kernel)
theorem s113_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_8 := ClosedCusp.Dyadic250.Wheel.B113S8.paid

def s113_9 := job113.block.steps[9]'(by decide +kernel)
theorem s113_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_9 := ClosedCusp.Dyadic250.Wheel.B113S9.paid

def s113_10 := job113.block.steps[10]'(by decide +kernel)
theorem s113_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_10 := ClosedCusp.Dyadic250.Wheel.B113S10.paid

def s113_11 := job113.block.steps[11]'(by decide +kernel)
theorem s113_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_11 := ClosedCusp.Dyadic250.Wheel.B113S11.paid

def s113_12 := job113.block.steps[12]'(by decide +kernel)
theorem s113_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_12 := ClosedCusp.Dyadic250.Wheel.B113S12.paid

def s113_13 := job113.block.steps[13]'(by decide +kernel)
theorem s113_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_13 := ClosedCusp.Dyadic250.Wheel.B113S13.paid

def s113_14 := job113.block.steps[14]'(by decide +kernel)
theorem s113_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_14 := ClosedCusp.Dyadic250.Wheel.B113S14.paid

def s113_15 := job113.block.steps[15]'(by decide +kernel)
theorem s113_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_15 := ClosedCusp.Dyadic250.Wheel.B113S15.paid

def s113_16 := job113.block.steps[16]'(by decide +kernel)
theorem s113_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_16 := ClosedCusp.Dyadic250.Wheel.B113S16.paid

def s113_17 := job113.block.steps[17]'(by decide +kernel)
theorem s113_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_17 := ClosedCusp.Dyadic250.Wheel.B113S17.paid

def s113_18 := job113.block.steps[18]'(by decide +kernel)
def caps113_18 : List (ℕ×ℕ) := [(47130,6568),(47775,6656),(48510,6747),(49245,6852),(50040,6953),(50940,7061),(51090,7073),(51315,7095),(51705,7149),(52410,7243),(53190,7345),(53970,7453),(54870,7560),(55695,7670)]
theorem s113_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_18 := ClosedCusp.Dyadic250.Wheel.B113S18.paid

theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2,s113_3,s113_4,s113_5,s113_6,s113_7,s113_8,s113_9,s113_10,s113_11,s113_12,s113_13,s113_14,s113_15,s113_16,s113_17,s113_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
  · exact s113_3_paid pe
  · exact s113_4_paid pe
  · exact s113_5_paid pe
  · exact s113_6_paid pe
  · exact s113_7_paid pe
  · exact s113_8_paid pe
  · exact s113_9_paid pe
  · exact s113_10_paid pe
  · exact s113_11_paid pe
  · exact s113_12_paid pe
  · exact s113_13_paid pe
  · exact s113_14_paid pe
  · exact s113_15_paid pe
  · exact s113_16_paid pe
  · exact s113_17_paid pe
  · exact s113_18_paid pe
#print axioms paid113
end
end ClosedCusp.Dyadic250.Exec
