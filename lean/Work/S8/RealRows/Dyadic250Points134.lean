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
import S8.RealRows.Dyadic250Wheel240
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s134_0 := job134.block.steps[0]'(by decide +kernel)
theorem s134_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_0 := by
  have src := CommonWheel250All.paid (134,0) (by decide +kernel) ActualS8Row250.job134 (ActualS8Row250.job134.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s134_1 := job134.block.steps[1]'(by decide +kernel)
theorem s134_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_1 := by
  have src := CommonWheel250All.paid (134,1) (by decide +kernel) ActualS8Row250.job134 (ActualS8Row250.job134.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s134_2 := job134.block.steps[2]'(by decide +kernel)
theorem s134_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_2 := by
  have src := CommonWheel250All.paid (134,2) (by decide +kernel) ActualS8Row250.job134 (ActualS8Row250.job134.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s134_3 := job134.block.steps[3]'(by decide +kernel)
theorem s134_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_3 := ClosedCusp.Dyadic250.Wheel.B134S3.paid

def s134_4 := job134.block.steps[4]'(by decide +kernel)
theorem s134_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job134 s134_4 := ClosedCusp.Dyadic250.Wheel.B134S4.paid

theorem paid134 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job134.block.steps, PrimeHeightJob r job134 s := by
  intro s hs
  change s∈[s134_0,s134_1,s134_2,s134_3,s134_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s134_0_paid pe
  · exact s134_1_paid pe
  · exact s134_2_paid pe
  · exact s134_3_paid pe
  · exact s134_4_paid pe
#print axioms paid134
def s135_0 := job135.block.steps[0]'(by decide +kernel)
theorem s135_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_0 := ClosedCusp.Dyadic250.Wheel.B135S0.paid

def s135_1 := job135.block.steps[1]'(by decide +kernel)
theorem s135_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_1 := by
  have src := CommonWheel250All.paid (135,1) (by decide +kernel) ActualS8Row250.job135 (ActualS8Row250.job135.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s135_2 := job135.block.steps[2]'(by decide +kernel)
theorem s135_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_2 := by
  have src := CommonWheel250All.paid (135,2) (by decide +kernel) ActualS8Row250.job135 (ActualS8Row250.job135.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s135_3 := job135.block.steps[3]'(by decide +kernel)
theorem s135_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_3 := ClosedCusp.Dyadic250.Wheel.B135S3.paid

def s135_4 := job135.block.steps[4]'(by decide +kernel)
theorem s135_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job135 s135_4 := ClosedCusp.Dyadic250.Wheel.B135S4.paid

theorem paid135 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job135.block.steps, PrimeHeightJob r job135 s := by
  intro s hs
  change s∈[s135_0,s135_1,s135_2,s135_3,s135_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s135_0_paid pe
  · exact s135_1_paid pe
  · exact s135_2_paid pe
  · exact s135_3_paid pe
  · exact s135_4_paid pe
#print axioms paid135
def s136_0 := job136.block.steps[0]'(by decide +kernel)
theorem s136_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_0 := ClosedCusp.Dyadic250.Wheel.B136S0.paid

def s136_1 := job136.block.steps[1]'(by decide +kernel)
theorem s136_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_1 := ClosedCusp.Dyadic250.Wheel.B136S1.paid

def s136_2 := job136.block.steps[2]'(by decide +kernel)
theorem s136_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_2 := by
  have src := CommonWheel250All.paid (136,2) (by decide +kernel) ActualS8Row250.job136 (ActualS8Row250.job136.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s136_3 := job136.block.steps[3]'(by decide +kernel)
theorem s136_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_3 := by
  have src := CommonWheel250All.paid (136,3) (by decide +kernel) ActualS8Row250.job136 (ActualS8Row250.job136.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s136_4 := job136.block.steps[4]'(by decide +kernel)
theorem s136_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_4 := by
  have src := CommonWheel250All.paid (136,4) (by decide +kernel) ActualS8Row250.job136 (ActualS8Row250.job136.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s136_5 := job136.block.steps[5]'(by decide +kernel)
theorem s136_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job136 s136_5 := by
  have src := CommonWheel250All.paid (136,5) (by decide +kernel) ActualS8Row250.job136 (ActualS8Row250.job136.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid136 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job136.block.steps, PrimeHeightJob r job136 s := by
  intro s hs
  change s∈[s136_0,s136_1,s136_2,s136_3,s136_4,s136_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s136_0_paid pe
  · exact s136_1_paid pe
  · exact s136_2_paid pe
  · exact s136_3_paid pe
  · exact s136_4_paid pe
  · exact s136_5_paid pe
#print axioms paid136
def s137_0 := job137.block.steps[0]'(by decide +kernel)
theorem s137_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_0 := by
  have src := CommonWheel250All.paid (137,0) (by decide +kernel) ActualS8Row250.job137 (ActualS8Row250.job137.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s137_1 := job137.block.steps[1]'(by decide +kernel)
theorem s137_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_1 := by
  have src := CommonWheel250All.paid (137,1) (by decide +kernel) ActualS8Row250.job137 (ActualS8Row250.job137.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s137_2 := job137.block.steps[2]'(by decide +kernel)
theorem s137_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_2 := by
  have src := CommonWheel250All.paid (137,2) (by decide +kernel) ActualS8Row250.job137 (ActualS8Row250.job137.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s137_3 := job137.block.steps[3]'(by decide +kernel)
theorem s137_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_3 := by
  have src := CommonWheel250All.paid (137,3) (by decide +kernel) ActualS8Row250.job137 (ActualS8Row250.job137.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s137_4 := job137.block.steps[4]'(by decide +kernel)
theorem s137_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job137 s137_4 := ClosedCusp.Dyadic250.Wheel.B137S4.paid

theorem paid137 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job137.block.steps, PrimeHeightJob r job137 s := by
  intro s hs
  change s∈[s137_0,s137_1,s137_2,s137_3,s137_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s137_0_paid pe
  · exact s137_1_paid pe
  · exact s137_2_paid pe
  · exact s137_3_paid pe
  · exact s137_4_paid pe
#print axioms paid137
end
end ClosedCusp.Dyadic250.Exec
