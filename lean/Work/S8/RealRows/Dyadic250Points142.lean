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
import S8.RealRows.Dyadic250Wheel240
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s142_0 := job142.block.steps[0]'(by decide +kernel)
theorem s142_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_0 := ClosedCusp.Dyadic250.Wheel.B142S0.paid

def s142_1 := job142.block.steps[1]'(by decide +kernel)
theorem s142_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_1 := ClosedCusp.Dyadic250.Wheel.B142S1.paid

def s142_2 := job142.block.steps[2]'(by decide +kernel)
theorem s142_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_2 := by
  have src := CommonWheel250All.paid (142,2) (by decide +kernel) ActualS8Row250.job142 (ActualS8Row250.job142.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s142_3 := job142.block.steps[3]'(by decide +kernel)
theorem s142_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_3 := by
  have src := CommonWheel250All.paid (142,3) (by decide +kernel) ActualS8Row250.job142 (ActualS8Row250.job142.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s142_4 := job142.block.steps[4]'(by decide +kernel)
theorem s142_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_4 := by
  have src := CommonWheel250All.paid (142,4) (by decide +kernel) ActualS8Row250.job142 (ActualS8Row250.job142.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s142_5 := job142.block.steps[5]'(by decide +kernel)
theorem s142_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job142 s142_5 := by
  have src := CommonWheel250All.paid (142,5) (by decide +kernel) ActualS8Row250.job142 (ActualS8Row250.job142.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid142 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job142.block.steps, PrimeHeightJob r job142 s := by
  intro s hs
  change s∈[s142_0,s142_1,s142_2,s142_3,s142_4,s142_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s142_0_paid pe
  · exact s142_1_paid pe
  · exact s142_2_paid pe
  · exact s142_3_paid pe
  · exact s142_4_paid pe
  · exact s142_5_paid pe
#print axioms paid142
def s143_0 := job143.block.steps[0]'(by decide +kernel)
theorem s143_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_0 := by
  have src := CommonWheel250All.paid (143,0) (by decide +kernel) ActualS8Row250.job143 (ActualS8Row250.job143.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s143_1 := job143.block.steps[1]'(by decide +kernel)
theorem s143_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_1 := by
  have src := CommonWheel250All.paid (143,1) (by decide +kernel) ActualS8Row250.job143 (ActualS8Row250.job143.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s143_2 := job143.block.steps[2]'(by decide +kernel)
theorem s143_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_2 := by
  have src := CommonWheel250All.paid (143,2) (by decide +kernel) ActualS8Row250.job143 (ActualS8Row250.job143.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s143_3 := job143.block.steps[3]'(by decide +kernel)
theorem s143_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_3 := by
  have src := CommonWheel250All.paid (143,3) (by decide +kernel) ActualS8Row250.job143 (ActualS8Row250.job143.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s143_4 := job143.block.steps[4]'(by decide +kernel)
theorem s143_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job143 s143_4 := by
  have src := CommonWheel250All.paid (143,4) (by decide +kernel) ActualS8Row250.job143 (ActualS8Row250.job143.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid143 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job143.block.steps, PrimeHeightJob r job143 s := by
  intro s hs
  change s∈[s143_0,s143_1,s143_2,s143_3,s143_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s143_0_paid pe
  · exact s143_1_paid pe
  · exact s143_2_paid pe
  · exact s143_3_paid pe
  · exact s143_4_paid pe
#print axioms paid143
def s144_0 := job144.block.steps[0]'(by decide +kernel)
theorem s144_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_0 := ClosedCusp.Dyadic250.Wheel.B144S0.paid

def s144_1 := job144.block.steps[1]'(by decide +kernel)
theorem s144_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_1 := by
  have src := CommonWheel250All.paid (144,1) (by decide +kernel) ActualS8Row250.job144 (ActualS8Row250.job144.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s144_2 := job144.block.steps[2]'(by decide +kernel)
theorem s144_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_2 := ClosedCusp.Dyadic250.Wheel.B144S2.paid

def s144_3 := job144.block.steps[3]'(by decide +kernel)
theorem s144_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_3 := ClosedCusp.Dyadic250.Wheel.B144S3.paid

def s144_4 := job144.block.steps[4]'(by decide +kernel)
theorem s144_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_4 := ClosedCusp.Dyadic250.Wheel.B144S4.paid

def s144_5 := job144.block.steps[5]'(by decide +kernel)
theorem s144_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job144 s144_5 := ClosedCusp.Dyadic250.Wheel.B144S5.paid

theorem paid144 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job144.block.steps, PrimeHeightJob r job144 s := by
  intro s hs
  change s∈[s144_0,s144_1,s144_2,s144_3,s144_4,s144_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s144_0_paid pe
  · exact s144_1_paid pe
  · exact s144_2_paid pe
  · exact s144_3_paid pe
  · exact s144_4_paid pe
  · exact s144_5_paid pe
#print axioms paid144
def s145_0 := job145.block.steps[0]'(by decide +kernel)
theorem s145_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_0 := ClosedCusp.Dyadic250.Wheel.B145S0.paid

def s145_1 := job145.block.steps[1]'(by decide +kernel)
theorem s145_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_1 := ClosedCusp.Dyadic250.Wheel.B145S1.paid

def s145_2 := job145.block.steps[2]'(by decide +kernel)
theorem s145_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_2 := ClosedCusp.Dyadic250.Wheel.B145S2.paid

def s145_3 := job145.block.steps[3]'(by decide +kernel)
def caps145_3 : List (ℕ×ℕ) := [(90,21)]
theorem s145_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_3 := ClosedCusp.Dyadic250.Wheel.B145S3.paid

def s145_4 := job145.block.steps[4]'(by decide +kernel)
def caps145_4 : List (ℕ×ℕ) := [(90,21)]
theorem s145_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job145 s145_4 := ClosedCusp.Dyadic250.Wheel.B145S4.paid

theorem paid145 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job145.block.steps, PrimeHeightJob r job145 s := by
  intro s hs
  change s∈[s145_0,s145_1,s145_2,s145_3,s145_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s145_0_paid pe
  · exact s145_1_paid pe
  · exact s145_2_paid pe
  · exact s145_3_paid pe
  · exact s145_4_paid pe
#print axioms paid145
end
end ClosedCusp.Dyadic250.Exec
