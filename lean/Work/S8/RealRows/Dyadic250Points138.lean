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
import S8.RealRows.Dyadic250Wheel240
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s138_0 := job138.block.steps[0]'(by decide +kernel)
theorem s138_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_0 := ClosedCusp.Dyadic250.Wheel.B138S0.paid

def s138_1 := job138.block.steps[1]'(by decide +kernel)
theorem s138_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_1 := ClosedCusp.Dyadic250.Wheel.B138S1.paid

def s138_2 := job138.block.steps[2]'(by decide +kernel)
theorem s138_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_2 := ClosedCusp.Dyadic250.Wheel.B138S2.paid

def s138_3 := job138.block.steps[3]'(by decide +kernel)
theorem s138_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_3 := ClosedCusp.Dyadic250.Wheel.B138S3.paid

def s138_4 := job138.block.steps[4]'(by decide +kernel)
theorem s138_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job138 s138_4 := ClosedCusp.Dyadic250.Wheel.B138S4.paid

theorem paid138 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job138.block.steps, PrimeHeightJob r job138 s := by
  intro s hs
  change s∈[s138_0,s138_1,s138_2,s138_3,s138_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s138_0_paid pe
  · exact s138_1_paid pe
  · exact s138_2_paid pe
  · exact s138_3_paid pe
  · exact s138_4_paid pe
#print axioms paid138
def s139_0 := job139.block.steps[0]'(by decide +kernel)
theorem s139_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_0 := ClosedCusp.Dyadic250.Wheel.B139S0.paid

def s139_1 := job139.block.steps[1]'(by decide +kernel)
theorem s139_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_1 := ClosedCusp.Dyadic250.Wheel.B139S1.paid

def s139_2 := job139.block.steps[2]'(by decide +kernel)
theorem s139_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_2 := ClosedCusp.Dyadic250.Wheel.B139S2.paid

def s139_3 := job139.block.steps[3]'(by decide +kernel)
theorem s139_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_3 := ClosedCusp.Dyadic250.Wheel.B139S3.paid

def s139_4 := job139.block.steps[4]'(by decide +kernel)
theorem s139_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job139 s139_4 := ClosedCusp.Dyadic250.Wheel.B139S4.paid

theorem paid139 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job139.block.steps, PrimeHeightJob r job139 s := by
  intro s hs
  change s∈[s139_0,s139_1,s139_2,s139_3,s139_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s139_0_paid pe
  · exact s139_1_paid pe
  · exact s139_2_paid pe
  · exact s139_3_paid pe
  · exact s139_4_paid pe
#print axioms paid139
def s140_0 := job140.block.steps[0]'(by decide +kernel)
theorem s140_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_0 := ClosedCusp.Dyadic250.Wheel.B140S0.paid

def s140_1 := job140.block.steps[1]'(by decide +kernel)
theorem s140_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_1 := ClosedCusp.Dyadic250.Wheel.B140S1.paid

def s140_2 := job140.block.steps[2]'(by decide +kernel)
theorem s140_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_2 := ClosedCusp.Dyadic250.Wheel.B140S2.paid

def s140_3 := job140.block.steps[3]'(by decide +kernel)
theorem s140_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_3 := by
  have src := CommonWheel250All.paid (140,3) (by decide +kernel) ActualS8Row250.job140 (ActualS8Row250.job140.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s140_4 := job140.block.steps[4]'(by decide +kernel)
theorem s140_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_4 := by
  have src := CommonWheel250All.paid (140,4) (by decide +kernel) ActualS8Row250.job140 (ActualS8Row250.job140.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s140_5 := job140.block.steps[5]'(by decide +kernel)
theorem s140_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job140 s140_5 := by
  have src := CommonWheel250All.paid (140,5) (by decide +kernel) ActualS8Row250.job140 (ActualS8Row250.job140.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid140 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job140.block.steps, PrimeHeightJob r job140 s := by
  intro s hs
  change s∈[s140_0,s140_1,s140_2,s140_3,s140_4,s140_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s140_0_paid pe
  · exact s140_1_paid pe
  · exact s140_2_paid pe
  · exact s140_3_paid pe
  · exact s140_4_paid pe
  · exact s140_5_paid pe
#print axioms paid140
def s141_0 := job141.block.steps[0]'(by decide +kernel)
theorem s141_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_0 := by
  have src := CommonWheel250All.paid (141,0) (by decide +kernel) ActualS8Row250.job141 (ActualS8Row250.job141.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s141_1 := job141.block.steps[1]'(by decide +kernel)
theorem s141_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_1 := by
  have src := CommonWheel250All.paid (141,1) (by decide +kernel) ActualS8Row250.job141 (ActualS8Row250.job141.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s141_2 := job141.block.steps[2]'(by decide +kernel)
theorem s141_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_2 := by
  have src := CommonWheel250All.paid (141,2) (by decide +kernel) ActualS8Row250.job141 (ActualS8Row250.job141.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s141_3 := job141.block.steps[3]'(by decide +kernel)
theorem s141_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_3 := ClosedCusp.Dyadic250.Wheel.B141S3.paid

def s141_4 := job141.block.steps[4]'(by decide +kernel)
theorem s141_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job141 s141_4 := ClosedCusp.Dyadic250.Wheel.B141S4.paid

theorem paid141 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job141.block.steps, PrimeHeightJob r job141 s := by
  intro s hs
  change s∈[s141_0,s141_1,s141_2,s141_3,s141_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s141_0_paid pe
  · exact s141_1_paid pe
  · exact s141_2_paid pe
  · exact s141_3_paid pe
  · exact s141_4_paid pe
#print axioms paid141
end
end ClosedCusp.Dyadic250.Exec
