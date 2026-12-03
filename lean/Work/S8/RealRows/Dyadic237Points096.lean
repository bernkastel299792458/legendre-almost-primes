import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import Caps67u4
import CapsGroup113
import S8.RealRows.CommonWheel237All
import CapsGroup127
import Caps67u1
import CapsGroup97
import CapsGroup109
import S8.RealRows.Dyadic237Wheel240
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s96_0 := job96.block.steps[0]'(by decide +kernel)
theorem s96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_0 := ClosedCusp.Dyadic237.Wheel.B96S0.paid

def s96_1 := job96.block.steps[1]'(by decide +kernel)
theorem s96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_1 := by
  have src := CommonWheel237All.paid (96,1) (by decide +kernel) ActualS8Row237.job96 (ActualS8Row237.job96.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s96_2 := job96.block.steps[2]'(by decide +kernel)
theorem s96_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_2 := by
  have src := CommonWheel237All.paid (96,2) (by decide +kernel) ActualS8Row237.job96 (ActualS8Row237.job96.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s96_3 := job96.block.steps[3]'(by decide +kernel)
theorem s96_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_3 := by
  have src := CommonWheel237All.paid (96,3) (by decide +kernel) ActualS8Row237.job96 (ActualS8Row237.job96.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s96_4 := job96.block.steps[4]'(by decide +kernel)
theorem s96_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_4 := ClosedCusp.Dyadic237.Wheel.B96S4.paid

def s96_5 := job96.block.steps[5]'(by decide +kernel)
theorem s96_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_5 := ClosedCusp.Dyadic237.Wheel.B96S5.paid

theorem paid96 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job96.block.steps, PrimeHeightJob r job96 s := by
  intro s hs
  change s∈[s96_0,s96_1,s96_2,s96_3,s96_4,s96_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s96_0_paid pe
  · exact s96_1_paid pe
  · exact s96_2_paid pe
  · exact s96_3_paid pe
  · exact s96_4_paid pe
  · exact s96_5_paid pe
#print axioms paid96
def s97_0 := job97.block.steps[0]'(by decide +kernel)
theorem s97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_0 := ClosedCusp.Dyadic237.Wheel.B97S0.paid

def s97_1 := job97.block.steps[1]'(by decide +kernel)
theorem s97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_1 := by
  have src := CommonWheel237All.paid (97,1) (by decide +kernel) ActualS8Row237.job97 (ActualS8Row237.job97.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s97_2 := job97.block.steps[2]'(by decide +kernel)
theorem s97_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_2 := by
  have src := CommonWheel237All.paid (97,2) (by decide +kernel) ActualS8Row237.job97 (ActualS8Row237.job97.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s97_3 := job97.block.steps[3]'(by decide +kernel)
theorem s97_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_3 := ClosedCusp.Dyadic237.Wheel.B97S3.paid

def s97_4 := job97.block.steps[4]'(by decide +kernel)
theorem s97_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_4 := ClosedCusp.Dyadic237.Wheel.B97S4.paid

theorem paid97 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job97.block.steps, PrimeHeightJob r job97 s := by
  intro s hs
  change s∈[s97_0,s97_1,s97_2,s97_3,s97_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s97_0_paid pe
  · exact s97_1_paid pe
  · exact s97_2_paid pe
  · exact s97_3_paid pe
  · exact s97_4_paid pe
#print axioms paid97
def s98_0 := job98.block.steps[0]'(by decide +kernel)
theorem s98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_0 := ClosedCusp.Dyadic237.Wheel.B98S0.paid

def s98_1 := job98.block.steps[1]'(by decide +kernel)
theorem s98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_1 := by
  have src := CommonWheel237All.paid (98,1) (by decide +kernel) ActualS8Row237.job98 (ActualS8Row237.job98.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s98_2 := job98.block.steps[2]'(by decide +kernel)
theorem s98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_2 := by
  have src := CommonWheel237All.paid (98,2) (by decide +kernel) ActualS8Row237.job98 (ActualS8Row237.job98.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s98_3 := job98.block.steps[3]'(by decide +kernel)
theorem s98_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_3 := by
  have src := CommonWheel237All.paid (98,3) (by decide +kernel) ActualS8Row237.job98 (ActualS8Row237.job98.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s98_4 := job98.block.steps[4]'(by decide +kernel)
theorem s98_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_4 := by
  have src := CommonWheel237All.paid (98,4) (by decide +kernel) ActualS8Row237.job98 (ActualS8Row237.job98.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s98_5 := job98.block.steps[5]'(by decide +kernel)
theorem s98_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_5 := by
  have src := CommonWheel237All.paid (98,5) (by decide +kernel) ActualS8Row237.job98 (ActualS8Row237.job98.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s99_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_0 := ClosedCusp.Dyadic237.Wheel.B99S0.paid

def s99_1 := job99.block.steps[1]'(by decide +kernel)
theorem s99_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_1 := ClosedCusp.Dyadic237.Wheel.B99S1.paid

def s99_2 := job99.block.steps[2]'(by decide +kernel)
theorem s99_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_2 := by
  have src := CommonWheel237All.paid (99,2) (by decide +kernel) ActualS8Row237.job99 (ActualS8Row237.job99.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s99_3 := job99.block.steps[3]'(by decide +kernel)
theorem s99_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_3 := by
  have src := CommonWheel237All.paid (99,3) (by decide +kernel) ActualS8Row237.job99 (ActualS8Row237.job99.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s99_4 := job99.block.steps[4]'(by decide +kernel)
theorem s99_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job99 s99_4 := by
  have src := CommonWheel237All.paid (99,4) (by decide +kernel) ActualS8Row237.job99 (ActualS8Row237.job99.block.steps[4]'(by decide +kernel)) rfl rfl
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
end
end ClosedCusp.Dyadic237.Exec
