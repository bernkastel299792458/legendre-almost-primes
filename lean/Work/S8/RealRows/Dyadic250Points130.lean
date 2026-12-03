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
import S8.RealRows.Dyadic250Wheel200
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s130_0 := job130.block.steps[0]'(by decide +kernel)
theorem s130_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_0 := ClosedCusp.Dyadic250.Wheel.B130S0.paid

def s130_1 := job130.block.steps[1]'(by decide +kernel)
theorem s130_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_1 := ClosedCusp.Dyadic250.Wheel.B130S1.paid

def s130_2 := job130.block.steps[2]'(by decide +kernel)
theorem s130_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_2 := ClosedCusp.Dyadic250.Wheel.B130S2.paid

def s130_3 := job130.block.steps[3]'(by decide +kernel)
theorem s130_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_3 := ClosedCusp.Dyadic250.Wheel.B130S3.paid

def s130_4 := job130.block.steps[4]'(by decide +kernel)
theorem s130_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job130 s130_4 := ClosedCusp.Dyadic250.Wheel.B130S4.paid

theorem paid130 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job130.block.steps, PrimeHeightJob r job130 s := by
  intro s hs
  change s∈[s130_0,s130_1,s130_2,s130_3,s130_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s130_0_paid pe
  · exact s130_1_paid pe
  · exact s130_2_paid pe
  · exact s130_3_paid pe
  · exact s130_4_paid pe
#print axioms paid130
def s131_0 := job131.block.steps[0]'(by decide +kernel)
theorem s131_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_0 := ClosedCusp.Dyadic250.Wheel.B131S0.paid

def s131_1 := job131.block.steps[1]'(by decide +kernel)
theorem s131_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_1 := ClosedCusp.Dyadic250.Wheel.B131S1.paid

def s131_2 := job131.block.steps[2]'(by decide +kernel)
theorem s131_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_2 := ClosedCusp.Dyadic250.Wheel.B131S2.paid

def s131_3 := job131.block.steps[3]'(by decide +kernel)
theorem s131_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_3 := ClosedCusp.Dyadic250.Wheel.B131S3.paid

def s131_4 := job131.block.steps[4]'(by decide +kernel)
theorem s131_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_4 := ClosedCusp.Dyadic250.Wheel.B131S4.paid

def s131_5 := job131.block.steps[5]'(by decide +kernel)
theorem s131_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job131 s131_5 := ClosedCusp.Dyadic250.Wheel.B131S5.paid

theorem paid131 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job131.block.steps, PrimeHeightJob r job131 s := by
  intro s hs
  change s∈[s131_0,s131_1,s131_2,s131_3,s131_4,s131_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s131_0_paid pe
  · exact s131_1_paid pe
  · exact s131_2_paid pe
  · exact s131_3_paid pe
  · exact s131_4_paid pe
  · exact s131_5_paid pe
#print axioms paid131
def s132_0 := job132.block.steps[0]'(by decide +kernel)
theorem s132_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_0 := ClosedCusp.Dyadic250.Wheel.B132S0.paid

def s132_1 := job132.block.steps[1]'(by decide +kernel)
theorem s132_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_1 := ClosedCusp.Dyadic250.Wheel.B132S1.paid

def s132_2 := job132.block.steps[2]'(by decide +kernel)
theorem s132_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_2 := ClosedCusp.Dyadic250.Wheel.B132S2.paid

def s132_3 := job132.block.steps[3]'(by decide +kernel)
theorem s132_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_3 := ClosedCusp.Dyadic250.Wheel.B132S3.paid

def s132_4 := job132.block.steps[4]'(by decide +kernel)
theorem s132_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job132 s132_4 := ClosedCusp.Dyadic250.Wheel.B132S4.paid

theorem paid132 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job132.block.steps, PrimeHeightJob r job132 s := by
  intro s hs
  change s∈[s132_0,s132_1,s132_2,s132_3,s132_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s132_0_paid pe
  · exact s132_1_paid pe
  · exact s132_2_paid pe
  · exact s132_3_paid pe
  · exact s132_4_paid pe
#print axioms paid132
def s133_0 := job133.block.steps[0]'(by decide +kernel)
theorem s133_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_0 := ClosedCusp.Dyadic250.Wheel.B133S0.paid

def s133_1 := job133.block.steps[1]'(by decide +kernel)
theorem s133_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_1 := by
  have src := CommonWheel250All.paid (133,1) (by decide +kernel) ActualS8Row250.job133 (ActualS8Row250.job133.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s133_2 := job133.block.steps[2]'(by decide +kernel)
theorem s133_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_2 := by
  have src := CommonWheel250All.paid (133,2) (by decide +kernel) ActualS8Row250.job133 (ActualS8Row250.job133.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s133_3 := job133.block.steps[3]'(by decide +kernel)
theorem s133_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_3 := ClosedCusp.Dyadic250.Wheel.B133S3.paid

def s133_4 := job133.block.steps[4]'(by decide +kernel)
theorem s133_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_4 := ClosedCusp.Dyadic250.Wheel.B133S4.paid

def s133_5 := job133.block.steps[5]'(by decide +kernel)
theorem s133_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job133 s133_5 := ClosedCusp.Dyadic250.Wheel.B133S5.paid

theorem paid133 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job133.block.steps, PrimeHeightJob r job133 s := by
  intro s hs
  change s∈[s133_0,s133_1,s133_2,s133_3,s133_4,s133_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s133_0_paid pe
  · exact s133_1_paid pe
  · exact s133_2_paid pe
  · exact s133_3_paid pe
  · exact s133_4_paid pe
  · exact s133_5_paid pe
#print axioms paid133
end
end ClosedCusp.Dyadic250.Exec
