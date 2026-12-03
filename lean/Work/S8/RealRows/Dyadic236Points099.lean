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
import S8.RealRows.Dyadic236Wheel200
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s99_0 := job99.block.steps[0]'(by decide +kernel)
theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 := ClosedCusp.Dyadic236.Wheel.B99S0.paid

def s99_1 := job99.block.steps[1]'(by decide +kernel)
theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 := by
  have src := CommonWheel236All.paid (99,1) (by decide +kernel) ActualS8Row236.job99 (ActualS8Row236.job99.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s99_2 := job99.block.steps[2]'(by decide +kernel)
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 := by
  have src := CommonWheel236All.paid (99,2) (by decide +kernel) ActualS8Row236.job99 (ActualS8Row236.job99.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s99_3 := job99.block.steps[3]'(by decide +kernel)
theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 := by
  have src := CommonWheel236All.paid (99,3) (by decide +kernel) ActualS8Row236.job99 (ActualS8Row236.job99.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s99_4 := job99.block.steps[4]'(by decide +kernel)
theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 := by
  have src := CommonWheel236All.paid (99,4) (by decide +kernel) ActualS8Row236.job99 (ActualS8Row236.job99.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid99 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job99.block.steps, PrimeHeightJob r job99 s := by
  intro s hs
  change s∈[s99_0,s99_1,s99_2,s99_3,s99_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s99_0_paid pe
  · exact s99_1_paid pe
  · exact s99_2_paid pe
  · exact s99_3_paid pe
  · exact s99_4_paid pe
#print axioms paid99
def s100_0 := job100.block.steps[0]'(by decide +kernel)
theorem s100_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_0 := by
  have src := CommonWheel236All.paid (100,0) (by decide +kernel) ActualS8Row236.job100 (ActualS8Row236.job100.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s100_1 := job100.block.steps[1]'(by decide +kernel)
theorem s100_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_1 := by
  have src := CommonWheel236All.paid (100,1) (by decide +kernel) ActualS8Row236.job100 (ActualS8Row236.job100.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s100_2 := job100.block.steps[2]'(by decide +kernel)
theorem s100_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_2 := by
  have src := CommonWheel236All.paid (100,2) (by decide +kernel) ActualS8Row236.job100 (ActualS8Row236.job100.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s100_3 := job100.block.steps[3]'(by decide +kernel)
theorem s100_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_3 := ClosedCusp.Dyadic236.Wheel.B100S3.paid

def s100_4 := job100.block.steps[4]'(by decide +kernel)
theorem s100_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_4 := by
  have src := CommonWheel236All.paid (100,4) (by decide +kernel) ActualS8Row236.job100 (ActualS8Row236.job100.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid100 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job100.block.steps, PrimeHeightJob r job100 s := by
  intro s hs
  change s∈[s100_0,s100_1,s100_2,s100_3,s100_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s100_0_paid pe
  · exact s100_1_paid pe
  · exact s100_2_paid pe
  · exact s100_3_paid pe
  · exact s100_4_paid pe
#print axioms paid100
def s101_0 := job101.block.steps[0]'(by decide +kernel)
theorem s101_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_0 := ClosedCusp.Dyadic236.Wheel.B101S0.paid

def s101_1 := job101.block.steps[1]'(by decide +kernel)
theorem s101_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_1 := ClosedCusp.Dyadic236.Wheel.B101S1.paid

def s101_2 := job101.block.steps[2]'(by decide +kernel)
theorem s101_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_2 := ClosedCusp.Dyadic236.Wheel.B101S2.paid

def s101_3 := job101.block.steps[3]'(by decide +kernel)
theorem s101_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_3 := ClosedCusp.Dyadic236.Wheel.B101S3.paid

def s101_4 := job101.block.steps[4]'(by decide +kernel)
theorem s101_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_4 := by
  have src := CommonWheel236All.paid (101,4) (by decide +kernel) ActualS8Row236.job101 (ActualS8Row236.job101.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s101_5 := job101.block.steps[5]'(by decide +kernel)
theorem s101_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_5 := by
  have src := CommonWheel236All.paid (101,5) (by decide +kernel) ActualS8Row236.job101 (ActualS8Row236.job101.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid101 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job101.block.steps, PrimeHeightJob r job101 s := by
  intro s hs
  change s∈[s101_0,s101_1,s101_2,s101_3,s101_4,s101_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s101_0_paid pe
  · exact s101_1_paid pe
  · exact s101_2_paid pe
  · exact s101_3_paid pe
  · exact s101_4_paid pe
  · exact s101_5_paid pe
#print axioms paid101
def s102_0 := job102.block.steps[0]'(by decide +kernel)
theorem s102_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_0 := ClosedCusp.Dyadic236.Wheel.B102S0.paid

def s102_1 := job102.block.steps[1]'(by decide +kernel)
theorem s102_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_1 := by
  have src := CommonWheel236All.paid (102,1) (by decide +kernel) ActualS8Row236.job102 (ActualS8Row236.job102.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s102_2 := job102.block.steps[2]'(by decide +kernel)
theorem s102_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_2 := by
  have src := CommonWheel236All.paid (102,2) (by decide +kernel) ActualS8Row236.job102 (ActualS8Row236.job102.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s102_3 := job102.block.steps[3]'(by decide +kernel)
theorem s102_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_3 := ClosedCusp.Dyadic236.Wheel.B102S3.paid

def s102_4 := job102.block.steps[4]'(by decide +kernel)
def caps102_4 : List (ℕ×ℕ) := [(246,50),(252,51)]
theorem s102_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job102 s102_4 := ClosedCusp.Dyadic236.Wheel.B102S4.paid

theorem paid102 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job102.block.steps, PrimeHeightJob r job102 s := by
  intro s hs
  change s∈[s102_0,s102_1,s102_2,s102_3,s102_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s102_0_paid pe
  · exact s102_1_paid pe
  · exact s102_2_paid pe
  · exact s102_3_paid pe
  · exact s102_4_paid pe
#print axioms paid102
end
end ClosedCusp.Dyadic236.Exec
