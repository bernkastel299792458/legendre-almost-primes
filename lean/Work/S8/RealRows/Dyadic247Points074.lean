import S8.RealRows.Dyadic247Plan
import S8.RealRows.Bank293Row247Block0
import S8.RealRows.Bank293Row247Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row247Block2
import CapsGroup127
import CapsGroup109
import CapsGroup113
import Caps73u10
import Caps67u10
import S8.RealRows.CommonWheel247All
import Caps73u4
import Caps67u4
import CapsGroup97
import Caps67u1
import S8.RealRows.Dyadic247Wheel40
import S8.RealRows.Dyadic247Wheel80
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s74_0 := job74.block.steps[0]'(by decide +kernel)
theorem s74_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_0 := ClosedCusp.Dyadic247.Wheel.B74S0.paid

def s74_1 := job74.block.steps[1]'(by decide +kernel)
theorem s74_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_1 := ClosedCusp.Dyadic247.Wheel.B74S1.paid

def s74_2 := job74.block.steps[2]'(by decide +kernel)
theorem s74_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_2 := ClosedCusp.Dyadic247.Wheel.B74S2.paid

def s74_3 := job74.block.steps[3]'(by decide +kernel)
theorem s74_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_3 := ClosedCusp.Dyadic247.Wheel.B74S3.paid

def s74_4 := job74.block.steps[4]'(by decide +kernel)
theorem s74_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_4 := ClosedCusp.Dyadic247.Wheel.B74S4.paid

def s74_5 := job74.block.steps[5]'(by decide +kernel)
theorem s74_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_5 := ClosedCusp.Dyadic247.Wheel.B74S5.paid

def s74_6 := job74.block.steps[6]'(by decide +kernel)
theorem s74_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_6 := ClosedCusp.Dyadic247.Wheel.B74S6.paid

def s74_7 := job74.block.steps[7]'(by decide +kernel)
theorem s74_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_7 := ClosedCusp.Dyadic247.Wheel.B74S7.paid

def s74_8 := job74.block.steps[8]'(by decide +kernel)
theorem s74_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_8 := ClosedCusp.Dyadic247.Wheel.B74S8.paid

def s74_9 := job74.block.steps[9]'(by decide +kernel)
theorem s74_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_9 := ClosedCusp.Dyadic247.Wheel.B74S9.paid

def s74_10 := job74.block.steps[10]'(by decide +kernel)
theorem s74_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_10 := ClosedCusp.Dyadic247.Wheel.B74S10.paid

def s74_11 := job74.block.steps[11]'(by decide +kernel)
theorem s74_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_11 := ClosedCusp.Dyadic247.Wheel.B74S11.paid

def s74_12 := job74.block.steps[12]'(by decide +kernel)
theorem s74_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_12 := ClosedCusp.Dyadic247.Wheel.B74S12.paid

def s74_13 := job74.block.steps[13]'(by decide +kernel)
theorem s74_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_13 := ClosedCusp.Dyadic247.Wheel.B74S13.paid

def s74_14 := job74.block.steps[14]'(by decide +kernel)
theorem s74_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_14 := ClosedCusp.Dyadic247.Wheel.B74S14.paid

def s74_15 := job74.block.steps[15]'(by decide +kernel)
theorem s74_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_15 := ClosedCusp.Dyadic247.Wheel.B74S15.paid

def s74_16 := job74.block.steps[16]'(by decide +kernel)
theorem s74_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_16 := ClosedCusp.Dyadic247.Wheel.B74S16.paid

def s74_17 := job74.block.steps[17]'(by decide +kernel)
theorem s74_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job74 s74_17 := ClosedCusp.Dyadic247.Wheel.B74S17.paid

theorem paid74 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job74.block.steps, PrimeHeightJob r job74 s := by
  intro s hs
  change s∈[s74_0,s74_1,s74_2,s74_3,s74_4,s74_5,s74_6,s74_7,s74_8,s74_9,s74_10,s74_11,s74_12,s74_13,s74_14,s74_15,s74_16,s74_17] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s74_0_paid pe
  · exact s74_1_paid pe
  · exact s74_2_paid pe
  · exact s74_3_paid pe
  · exact s74_4_paid pe
  · exact s74_5_paid pe
  · exact s74_6_paid pe
  · exact s74_7_paid pe
  · exact s74_8_paid pe
  · exact s74_9_paid pe
  · exact s74_10_paid pe
  · exact s74_11_paid pe
  · exact s74_12_paid pe
  · exact s74_13_paid pe
  · exact s74_14_paid pe
  · exact s74_15_paid pe
  · exact s74_16_paid pe
  · exact s74_17_paid pe
#print axioms paid74
def s75_0 := job75.block.steps[0]'(by decide +kernel)
theorem s75_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_0 := ClosedCusp.Dyadic247.Wheel.B75S0.paid

def s75_1 := job75.block.steps[1]'(by decide +kernel)
theorem s75_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_1 := ClosedCusp.Dyadic247.Wheel.B75S1.paid

def s75_2 := job75.block.steps[2]'(by decide +kernel)
theorem s75_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_2 := ClosedCusp.Dyadic247.Wheel.B75S2.paid

def s75_3 := job75.block.steps[3]'(by decide +kernel)
theorem s75_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_3 := ClosedCusp.Dyadic247.Wheel.B75S3.paid

def s75_4 := job75.block.steps[4]'(by decide +kernel)
theorem s75_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_4 := ClosedCusp.Dyadic247.Wheel.B75S4.paid

def s75_5 := job75.block.steps[5]'(by decide +kernel)
theorem s75_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_5 := ClosedCusp.Dyadic247.Wheel.B75S5.paid

def s75_6 := job75.block.steps[6]'(by decide +kernel)
theorem s75_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_6 := ClosedCusp.Dyadic247.Wheel.B75S6.paid

def s75_7 := job75.block.steps[7]'(by decide +kernel)
theorem s75_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_7 := ClosedCusp.Dyadic247.Wheel.B75S7.paid

def s75_8 := job75.block.steps[8]'(by decide +kernel)
theorem s75_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_8 := ClosedCusp.Dyadic247.Wheel.B75S8.paid

def s75_9 := job75.block.steps[9]'(by decide +kernel)
theorem s75_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_9 := ClosedCusp.Dyadic247.Wheel.B75S9.paid

def s75_10 := job75.block.steps[10]'(by decide +kernel)
theorem s75_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_10 := ClosedCusp.Dyadic247.Wheel.B75S10.paid

def s75_11 := job75.block.steps[11]'(by decide +kernel)
theorem s75_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_11 := ClosedCusp.Dyadic247.Wheel.B75S11.paid

def s75_12 := job75.block.steps[12]'(by decide +kernel)
theorem s75_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_12 := ClosedCusp.Dyadic247.Wheel.B75S12.paid

def s75_13 := job75.block.steps[13]'(by decide +kernel)
theorem s75_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_13 := ClosedCusp.Dyadic247.Wheel.B75S13.paid

def s75_14 := job75.block.steps[14]'(by decide +kernel)
theorem s75_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_14 := ClosedCusp.Dyadic247.Wheel.B75S14.paid

def s75_15 := job75.block.steps[15]'(by decide +kernel)
theorem s75_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_15 := ClosedCusp.Dyadic247.Wheel.B75S15.paid

def s75_16 := job75.block.steps[16]'(by decide +kernel)
theorem s75_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_16 := ClosedCusp.Dyadic247.Wheel.B75S16.paid

def s75_17 := job75.block.steps[17]'(by decide +kernel)
theorem s75_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_17 := ClosedCusp.Dyadic247.Wheel.B75S17.paid

def s75_18 := job75.block.steps[18]'(by decide +kernel)
theorem s75_18_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job75 s75_18 := ClosedCusp.Dyadic247.Wheel.B75S18.paid

theorem paid75 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job75.block.steps, PrimeHeightJob r job75 s := by
  intro s hs
  change s∈[s75_0,s75_1,s75_2,s75_3,s75_4,s75_5,s75_6,s75_7,s75_8,s75_9,s75_10,s75_11,s75_12,s75_13,s75_14,s75_15,s75_16,s75_17,s75_18] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s75_0_paid pe
  · exact s75_1_paid pe
  · exact s75_2_paid pe
  · exact s75_3_paid pe
  · exact s75_4_paid pe
  · exact s75_5_paid pe
  · exact s75_6_paid pe
  · exact s75_7_paid pe
  · exact s75_8_paid pe
  · exact s75_9_paid pe
  · exact s75_10_paid pe
  · exact s75_11_paid pe
  · exact s75_12_paid pe
  · exact s75_13_paid pe
  · exact s75_14_paid pe
  · exact s75_15_paid pe
  · exact s75_16_paid pe
  · exact s75_17_paid pe
  · exact s75_18_paid pe
#print axioms paid75
def s76_0 := job76.block.steps[0]'(by decide +kernel)
theorem s76_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_0 := ClosedCusp.Dyadic247.Wheel.B76S0.paid

def s76_1 := job76.block.steps[1]'(by decide +kernel)
theorem s76_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_1 := ClosedCusp.Dyadic247.Wheel.B76S1.paid

def s76_2 := job76.block.steps[2]'(by decide +kernel)
theorem s76_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_2 := ClosedCusp.Dyadic247.Wheel.B76S2.paid

def s76_3 := job76.block.steps[3]'(by decide +kernel)
theorem s76_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_3 := ClosedCusp.Dyadic247.Wheel.B76S3.paid

def s76_4 := job76.block.steps[4]'(by decide +kernel)
theorem s76_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_4 := ClosedCusp.Dyadic247.Wheel.B76S4.paid

def s76_5 := job76.block.steps[5]'(by decide +kernel)
theorem s76_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_5 := ClosedCusp.Dyadic247.Wheel.B76S5.paid

def s76_6 := job76.block.steps[6]'(by decide +kernel)
theorem s76_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_6 := ClosedCusp.Dyadic247.Wheel.B76S6.paid

def s76_7 := job76.block.steps[7]'(by decide +kernel)
theorem s76_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_7 := ClosedCusp.Dyadic247.Wheel.B76S7.paid

def s76_8 := job76.block.steps[8]'(by decide +kernel)
theorem s76_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_8 := ClosedCusp.Dyadic247.Wheel.B76S8.paid

def s76_9 := job76.block.steps[9]'(by decide +kernel)
theorem s76_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_9 := ClosedCusp.Dyadic247.Wheel.B76S9.paid

def s76_10 := job76.block.steps[10]'(by decide +kernel)
theorem s76_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_10 := ClosedCusp.Dyadic247.Wheel.B76S10.paid

def s76_11 := job76.block.steps[11]'(by decide +kernel)
theorem s76_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_11 := ClosedCusp.Dyadic247.Wheel.B76S11.paid

def s76_12 := job76.block.steps[12]'(by decide +kernel)
theorem s76_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_12 := ClosedCusp.Dyadic247.Wheel.B76S12.paid

def s76_13 := job76.block.steps[13]'(by decide +kernel)
theorem s76_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_13 := ClosedCusp.Dyadic247.Wheel.B76S13.paid

def s76_14 := job76.block.steps[14]'(by decide +kernel)
theorem s76_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_14 := ClosedCusp.Dyadic247.Wheel.B76S14.paid

def s76_15 := job76.block.steps[15]'(by decide +kernel)
theorem s76_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_15 := ClosedCusp.Dyadic247.Wheel.B76S15.paid

def s76_16 := job76.block.steps[16]'(by decide +kernel)
theorem s76_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_16 := ClosedCusp.Dyadic247.Wheel.B76S16.paid

def s76_17 := job76.block.steps[17]'(by decide +kernel)
theorem s76_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_17 := ClosedCusp.Dyadic247.Wheel.B76S17.paid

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
theorem s77_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_0 := ClosedCusp.Dyadic247.Wheel.B77S0.paid

def s77_1 := job77.block.steps[1]'(by decide +kernel)
theorem s77_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_1 := ClosedCusp.Dyadic247.Wheel.B77S1.paid

def s77_2 := job77.block.steps[2]'(by decide +kernel)
theorem s77_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_2 := ClosedCusp.Dyadic247.Wheel.B77S2.paid

def s77_3 := job77.block.steps[3]'(by decide +kernel)
theorem s77_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_3 := ClosedCusp.Dyadic247.Wheel.B77S3.paid

def s77_4 := job77.block.steps[4]'(by decide +kernel)
theorem s77_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_4 := ClosedCusp.Dyadic247.Wheel.B77S4.paid

def s77_5 := job77.block.steps[5]'(by decide +kernel)
theorem s77_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_5 := ClosedCusp.Dyadic247.Wheel.B77S5.paid

def s77_6 := job77.block.steps[6]'(by decide +kernel)
theorem s77_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_6 := ClosedCusp.Dyadic247.Wheel.B77S6.paid

def s77_7 := job77.block.steps[7]'(by decide +kernel)
theorem s77_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_7 := ClosedCusp.Dyadic247.Wheel.B77S7.paid

def s77_8 := job77.block.steps[8]'(by decide +kernel)
theorem s77_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_8 := ClosedCusp.Dyadic247.Wheel.B77S8.paid

def s77_9 := job77.block.steps[9]'(by decide +kernel)
theorem s77_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_9 := ClosedCusp.Dyadic247.Wheel.B77S9.paid

def s77_10 := job77.block.steps[10]'(by decide +kernel)
theorem s77_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_10 := ClosedCusp.Dyadic247.Wheel.B77S10.paid

def s77_11 := job77.block.steps[11]'(by decide +kernel)
theorem s77_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_11 := ClosedCusp.Dyadic247.Wheel.B77S11.paid

def s77_12 := job77.block.steps[12]'(by decide +kernel)
theorem s77_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_12 := ClosedCusp.Dyadic247.Wheel.B77S12.paid

def s77_13 := job77.block.steps[13]'(by decide +kernel)
theorem s77_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_13 := ClosedCusp.Dyadic247.Wheel.B77S13.paid

def s77_14 := job77.block.steps[14]'(by decide +kernel)
theorem s77_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_14 := ClosedCusp.Dyadic247.Wheel.B77S14.paid

def s77_15 := job77.block.steps[15]'(by decide +kernel)
theorem s77_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_15 := ClosedCusp.Dyadic247.Wheel.B77S15.paid

def s77_16 := job77.block.steps[16]'(by decide +kernel)
theorem s77_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_16 := ClosedCusp.Dyadic247.Wheel.B77S16.paid

def s77_17 := job77.block.steps[17]'(by decide +kernel)
theorem s77_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_17 := ClosedCusp.Dyadic247.Wheel.B77S17.paid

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
end
end ClosedCusp.Dyadic247.Exec
