import S8.RealRows.Dyadic244Plan
import S8.RealRows.Funded244
import RowWheel
import Caps67u4
import CapsGroup127
import S8.RealRows.CommonWheel244All
import Caps73u1
import Caps67u1
import CapsGroup97
import S8.RealRows.Dyadic244Wheel200
import S8.RealRows.Dyadic244Wheel240
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s98_0 := job98.block.steps[0]'(by decide +kernel)
theorem s98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_0 := ClosedCusp.Dyadic244.Wheel.B98S0.paid

def s98_1 := job98.block.steps[1]'(by decide +kernel)
theorem s98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_1 := by
  have src := CommonWheel244All.paid (98,1) (by decide +kernel) ActualS8Row244.job98 (ActualS8Row244.job98.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s98_2 := job98.block.steps[2]'(by decide +kernel)
theorem s98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_2 := by
  have src := CommonWheel244All.paid (98,2) (by decide +kernel) ActualS8Row244.job98 (ActualS8Row244.job98.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s98_3 := job98.block.steps[3]'(by decide +kernel)
theorem s98_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_3 := by
  have src := CommonWheel244All.paid (98,3) (by decide +kernel) ActualS8Row244.job98 (ActualS8Row244.job98.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s98_4 := job98.block.steps[4]'(by decide +kernel)
theorem s98_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_4 := ClosedCusp.Dyadic244.Wheel.B98S4.paid

def s98_5 := job98.block.steps[5]'(by decide +kernel)
theorem s98_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_5 := ClosedCusp.Dyadic244.Wheel.B98S5.paid

theorem paid98 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job98.block.steps, PrimeHeightJob r job98 s := by
  intro s hs
  change s∈[s98_0,s98_1,s98_2,s98_3,s98_4,s98_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s98_0_paid pe
  · exact s98_1_paid pe
  · exact s98_2_paid pe
  · exact s98_3_paid pe
  · exact s98_4_paid pe
  · exact s98_5_paid pe
#print axioms paid98
def s99_0 := job99.block.steps[0]'(by decide +kernel)
theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 := ClosedCusp.Dyadic244.Wheel.B99S0.paid

def s99_1 := job99.block.steps[1]'(by decide +kernel)
theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 := by
  have src := CommonWheel244All.paid (99,1) (by decide +kernel) ActualS8Row244.job99 (ActualS8Row244.job99.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s99_2 := job99.block.steps[2]'(by decide +kernel)
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 := by
  have src := CommonWheel244All.paid (99,2) (by decide +kernel) ActualS8Row244.job99 (ActualS8Row244.job99.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s99_3 := job99.block.steps[3]'(by decide +kernel)
theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 := by
  have src := CommonWheel244All.paid (99,3) (by decide +kernel) ActualS8Row244.job99 (ActualS8Row244.job99.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s99_4 := job99.block.steps[4]'(by decide +kernel)
theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 := ClosedCusp.Dyadic244.Wheel.B99S4.paid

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
theorem s100_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_0 := ClosedCusp.Dyadic244.Wheel.B100S0.paid

def s100_1 := job100.block.steps[1]'(by decide +kernel)
theorem s100_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_1 := ClosedCusp.Dyadic244.Wheel.B100S1.paid

def s100_2 := job100.block.steps[2]'(by decide +kernel)
theorem s100_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_2 := by
  have src := CommonWheel244All.paid (100,2) (by decide +kernel) ActualS8Row244.job100 (ActualS8Row244.job100.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s100_3 := job100.block.steps[3]'(by decide +kernel)
theorem s100_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_3 := by
  have src := CommonWheel244All.paid (100,3) (by decide +kernel) ActualS8Row244.job100 (ActualS8Row244.job100.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s100_4 := job100.block.steps[4]'(by decide +kernel)
theorem s100_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job100 s100_4 := by
  have src := CommonWheel244All.paid (100,4) (by decide +kernel) ActualS8Row244.job100 (ActualS8Row244.job100.block.steps[4]'(by decide +kernel)) rfl rfl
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
theorem s101_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_0 := by
  have src := CommonWheel244All.paid (101,0) (by decide +kernel) ActualS8Row244.job101 (ActualS8Row244.job101.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s101_1 := job101.block.steps[1]'(by decide +kernel)
theorem s101_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_1 := by
  have src := CommonWheel244All.paid (101,1) (by decide +kernel) ActualS8Row244.job101 (ActualS8Row244.job101.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s101_2 := job101.block.steps[2]'(by decide +kernel)
theorem s101_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_2 := by
  have src := CommonWheel244All.paid (101,2) (by decide +kernel) ActualS8Row244.job101 (ActualS8Row244.job101.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s101_3 := job101.block.steps[3]'(by decide +kernel)
theorem s101_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_3 := by
  have src := CommonWheel244All.paid (101,3) (by decide +kernel) ActualS8Row244.job101 (ActualS8Row244.job101.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s101_4 := job101.block.steps[4]'(by decide +kernel)
theorem s101_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_4 := by
  have src := CommonWheel244All.paid (101,4) (by decide +kernel) ActualS8Row244.job101 (ActualS8Row244.job101.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s101_5 := job101.block.steps[5]'(by decide +kernel)
theorem s101_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job101 s101_5 := ClosedCusp.Dyadic244.Wheel.B101S5.paid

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
end
end ClosedCusp.Dyadic244.Exec
