import S8.RealRows.Dyadic240Plan
import S8.RealRows.Bank293Row240Block0
import S8.RealRows.Bank293Row240Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row240Block2
import S8.RealRows.CommonWheel240All
import S8.RealRows.Bank293Row240Block3
import CapsGroup97
import Caps67u4
import Caps67u1
import CapsGroup127
import S8.RealRows.Bank293Row240Block4
import CapsGroup109
import S8.RealRows.Dyadic240Wheel80
import S8.RealRows.Dyadic240Wheel120
import S8.RealRows.Dyadic240Wheel160
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s76_0 := job76.block.steps[0]'(by decide +kernel)
theorem s76_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_0 := ClosedCusp.Dyadic240.Wheel.B76S0.paid

def s76_1 := job76.block.steps[1]'(by decide +kernel)
theorem s76_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_1 := ClosedCusp.Dyadic240.Wheel.B76S1.paid

def s76_2 := job76.block.steps[2]'(by decide +kernel)
theorem s76_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_2 := ClosedCusp.Dyadic240.Wheel.B76S2.paid

def s76_3 := job76.block.steps[3]'(by decide +kernel)
theorem s76_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_3 := ClosedCusp.Dyadic240.Wheel.B76S3.paid

def s76_4 := job76.block.steps[4]'(by decide +kernel)
theorem s76_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_4 := ClosedCusp.Dyadic240.Wheel.B76S4.paid

def s76_5 := job76.block.steps[5]'(by decide +kernel)
theorem s76_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_5 := ClosedCusp.Dyadic240.Wheel.B76S5.paid

def s76_6 := job76.block.steps[6]'(by decide +kernel)
theorem s76_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_6 := ClosedCusp.Dyadic240.Wheel.B76S6.paid

def s76_7 := job76.block.steps[7]'(by decide +kernel)
theorem s76_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_7 := ClosedCusp.Dyadic240.Wheel.B76S7.paid

def s76_8 := job76.block.steps[8]'(by decide +kernel)
theorem s76_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_8 := ClosedCusp.Dyadic240.Wheel.B76S8.paid

def s76_9 := job76.block.steps[9]'(by decide +kernel)
theorem s76_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_9 := ClosedCusp.Dyadic240.Wheel.B76S9.paid

def s76_10 := job76.block.steps[10]'(by decide +kernel)
theorem s76_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_10 := ClosedCusp.Dyadic240.Wheel.B76S10.paid

def s76_11 := job76.block.steps[11]'(by decide +kernel)
theorem s76_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_11 := ClosedCusp.Dyadic240.Wheel.B76S11.paid

def s76_12 := job76.block.steps[12]'(by decide +kernel)
theorem s76_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_12 := ClosedCusp.Dyadic240.Wheel.B76S12.paid

def s76_13 := job76.block.steps[13]'(by decide +kernel)
theorem s76_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_13 := ClosedCusp.Dyadic240.Wheel.B76S13.paid

def s76_14 := job76.block.steps[14]'(by decide +kernel)
theorem s76_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_14 := ClosedCusp.Dyadic240.Wheel.B76S14.paid

def s76_15 := job76.block.steps[15]'(by decide +kernel)
theorem s76_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_15 := ClosedCusp.Dyadic240.Wheel.B76S15.paid

def s76_16 := job76.block.steps[16]'(by decide +kernel)
theorem s76_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_16 := ClosedCusp.Dyadic240.Wheel.B76S16.paid

def s76_17 := job76.block.steps[17]'(by decide +kernel)
theorem s76_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job76 s76_17 := ClosedCusp.Dyadic240.Wheel.B76S17.paid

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
theorem s77_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_0 := ClosedCusp.Dyadic240.Wheel.B77S0.paid

def s77_1 := job77.block.steps[1]'(by decide +kernel)
theorem s77_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_1 := ClosedCusp.Dyadic240.Wheel.B77S1.paid

def s77_2 := job77.block.steps[2]'(by decide +kernel)
theorem s77_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_2 := ClosedCusp.Dyadic240.Wheel.B77S2.paid

def s77_3 := job77.block.steps[3]'(by decide +kernel)
theorem s77_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_3 := ClosedCusp.Dyadic240.Wheel.B77S3.paid

def s77_4 := job77.block.steps[4]'(by decide +kernel)
theorem s77_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_4 := ClosedCusp.Dyadic240.Wheel.B77S4.paid

def s77_5 := job77.block.steps[5]'(by decide +kernel)
theorem s77_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_5 := ClosedCusp.Dyadic240.Wheel.B77S5.paid

def s77_6 := job77.block.steps[6]'(by decide +kernel)
theorem s77_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_6 := ClosedCusp.Dyadic240.Wheel.B77S6.paid

def s77_7 := job77.block.steps[7]'(by decide +kernel)
theorem s77_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_7 := ClosedCusp.Dyadic240.Wheel.B77S7.paid

def s77_8 := job77.block.steps[8]'(by decide +kernel)
theorem s77_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_8 := ClosedCusp.Dyadic240.Wheel.B77S8.paid

def s77_9 := job77.block.steps[9]'(by decide +kernel)
theorem s77_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_9 := ClosedCusp.Dyadic240.Wheel.B77S9.paid

def s77_10 := job77.block.steps[10]'(by decide +kernel)
theorem s77_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_10 := ClosedCusp.Dyadic240.Wheel.B77S10.paid

def s77_11 := job77.block.steps[11]'(by decide +kernel)
theorem s77_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_11 := ClosedCusp.Dyadic240.Wheel.B77S11.paid

def s77_12 := job77.block.steps[12]'(by decide +kernel)
theorem s77_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_12 := ClosedCusp.Dyadic240.Wheel.B77S12.paid

def s77_13 := job77.block.steps[13]'(by decide +kernel)
theorem s77_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_13 := ClosedCusp.Dyadic240.Wheel.B77S13.paid

def s77_14 := job77.block.steps[14]'(by decide +kernel)
theorem s77_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_14 := ClosedCusp.Dyadic240.Wheel.B77S14.paid

def s77_15 := job77.block.steps[15]'(by decide +kernel)
theorem s77_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_15 := ClosedCusp.Dyadic240.Wheel.B77S15.paid

def s77_16 := job77.block.steps[16]'(by decide +kernel)
theorem s77_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_16 := ClosedCusp.Dyadic240.Wheel.B77S16.paid

def s77_17 := job77.block.steps[17]'(by decide +kernel)
theorem s77_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job77 s77_17 := ClosedCusp.Dyadic240.Wheel.B77S17.paid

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
theorem s78_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_0 := ClosedCusp.Dyadic240.Wheel.B78S0.paid

def s78_1 := job78.block.steps[1]'(by decide +kernel)
theorem s78_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_1 := ClosedCusp.Dyadic240.Wheel.B78S1.paid

def s78_2 := job78.block.steps[2]'(by decide +kernel)
theorem s78_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_2 := ClosedCusp.Dyadic240.Wheel.B78S2.paid

def s78_3 := job78.block.steps[3]'(by decide +kernel)
theorem s78_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_3 := ClosedCusp.Dyadic240.Wheel.B78S3.paid

def s78_4 := job78.block.steps[4]'(by decide +kernel)
theorem s78_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_4 := ClosedCusp.Dyadic240.Wheel.B78S4.paid

def s78_5 := job78.block.steps[5]'(by decide +kernel)
theorem s78_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_5 := ClosedCusp.Dyadic240.Wheel.B78S5.paid

def s78_6 := job78.block.steps[6]'(by decide +kernel)
theorem s78_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_6 := ClosedCusp.Dyadic240.Wheel.B78S6.paid

def s78_7 := job78.block.steps[7]'(by decide +kernel)
theorem s78_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_7 := ClosedCusp.Dyadic240.Wheel.B78S7.paid

def s78_8 := job78.block.steps[8]'(by decide +kernel)
theorem s78_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_8 := ClosedCusp.Dyadic240.Wheel.B78S8.paid

def s78_9 := job78.block.steps[9]'(by decide +kernel)
theorem s78_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_9 := ClosedCusp.Dyadic240.Wheel.B78S9.paid

def s78_10 := job78.block.steps[10]'(by decide +kernel)
theorem s78_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_10 := ClosedCusp.Dyadic240.Wheel.B78S10.paid

def s78_11 := job78.block.steps[11]'(by decide +kernel)
theorem s78_11_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_11 := ClosedCusp.Dyadic240.Wheel.B78S11.paid

def s78_12 := job78.block.steps[12]'(by decide +kernel)
theorem s78_12_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_12 := ClosedCusp.Dyadic240.Wheel.B78S12.paid

def s78_13 := job78.block.steps[13]'(by decide +kernel)
theorem s78_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_13 := ClosedCusp.Dyadic240.Wheel.B78S13.paid

def s78_14 := job78.block.steps[14]'(by decide +kernel)
theorem s78_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_14 := ClosedCusp.Dyadic240.Wheel.B78S14.paid

def s78_15 := job78.block.steps[15]'(by decide +kernel)
theorem s78_15_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_15 := ClosedCusp.Dyadic240.Wheel.B78S15.paid

def s78_16 := job78.block.steps[16]'(by decide +kernel)
theorem s78_16_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_16 := ClosedCusp.Dyadic240.Wheel.B78S16.paid

def s78_17 := job78.block.steps[17]'(by decide +kernel)
theorem s78_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_17 := ClosedCusp.Dyadic240.Wheel.B78S17.paid

def s78_18 := job78.block.steps[18]'(by decide +kernel)
theorem s78_18_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job78 s78_18 := ClosedCusp.Dyadic240.Wheel.B78S18.paid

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
theorem s79_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_0 := ClosedCusp.Dyadic240.Wheel.B79S0.paid

def s79_1 := job79.block.steps[1]'(by decide +kernel)
theorem s79_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_1 := ClosedCusp.Dyadic240.Wheel.B79S1.paid

def s79_2 := job79.block.steps[2]'(by decide +kernel)
theorem s79_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_2 := ClosedCusp.Dyadic240.Wheel.B79S2.paid

def s79_3 := job79.block.steps[3]'(by decide +kernel)
theorem s79_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_3 := ClosedCusp.Dyadic240.Wheel.B79S3.paid

def s79_4 := job79.block.steps[4]'(by decide +kernel)
theorem s79_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_4 := ClosedCusp.Dyadic240.Wheel.B79S4.paid

def s79_5 := job79.block.steps[5]'(by decide +kernel)
theorem s79_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_5 := ClosedCusp.Dyadic240.Wheel.B79S5.paid

def s79_6 := job79.block.steps[6]'(by decide +kernel)
theorem s79_6_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_6 := ClosedCusp.Dyadic240.Wheel.B79S6.paid

def s79_7 := job79.block.steps[7]'(by decide +kernel)
theorem s79_7_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_7 := ClosedCusp.Dyadic240.Wheel.B79S7.paid

def s79_8 := job79.block.steps[8]'(by decide +kernel)
theorem s79_8_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_8 := ClosedCusp.Dyadic240.Wheel.B79S8.paid

def s79_9 := job79.block.steps[9]'(by decide +kernel)
theorem s79_9_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_9 := ClosedCusp.Dyadic240.Wheel.B79S9.paid

def s79_10 := job79.block.steps[10]'(by decide +kernel)
theorem s79_10_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_10 := ClosedCusp.Dyadic240.Wheel.B79S10.paid

def s79_11 := job79.block.steps[11]'(by decide +kernel)
theorem s79_11_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_11 := ClosedCusp.Dyadic240.Wheel.B79S11.paid

def s79_12 := job79.block.steps[12]'(by decide +kernel)
theorem s79_12_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_12 := ClosedCusp.Dyadic240.Wheel.B79S12.paid

def s79_13 := job79.block.steps[13]'(by decide +kernel)
theorem s79_13_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_13 := ClosedCusp.Dyadic240.Wheel.B79S13.paid

def s79_14 := job79.block.steps[14]'(by decide +kernel)
theorem s79_14_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_14 := ClosedCusp.Dyadic240.Wheel.B79S14.paid

def s79_15 := job79.block.steps[15]'(by decide +kernel)
theorem s79_15_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_15 := ClosedCusp.Dyadic240.Wheel.B79S15.paid

def s79_16 := job79.block.steps[16]'(by decide +kernel)
theorem s79_16_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_16 := ClosedCusp.Dyadic240.Wheel.B79S16.paid

def s79_17 := job79.block.steps[17]'(by decide +kernel)
theorem s79_17_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job79 s79_17 := ClosedCusp.Dyadic240.Wheel.B79S17.paid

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
end ClosedCusp.Dyadic240.Exec
