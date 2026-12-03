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
import S8.RealRows.Dyadic250Wheel280
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s154_0 := job154.block.steps[0]'(by decide +kernel)
def caps154_0 : List (ℕ×ℕ) := [(21,7)]
theorem s154_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_0 := ClosedCusp.Dyadic250.Wheel.B154S0.paid

def s154_1 := job154.block.steps[1]'(by decide +kernel)
theorem s154_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_1 := ClosedCusp.Dyadic250.Wheel.B154S1.paid

def s154_2 := job154.block.steps[2]'(by decide +kernel)
theorem s154_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_2 := ClosedCusp.Dyadic250.Wheel.B154S2.paid

def s154_3 := job154.block.steps[3]'(by decide +kernel)
theorem s154_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_3 := ClosedCusp.Dyadic250.Wheel.B154S3.paid

def s154_4 := job154.block.steps[4]'(by decide +kernel)
def caps154_4 : List (ℕ×ℕ) := [(21,7)]
theorem s154_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job154 s154_4 := ClosedCusp.Dyadic250.Wheel.B154S4.paid

theorem paid154 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job154.block.steps, PrimeHeightJob r job154 s := by
  intro s hs
  change s∈[s154_0,s154_1,s154_2,s154_3,s154_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s154_0_paid pe
  · exact s154_1_paid pe
  · exact s154_2_paid pe
  · exact s154_3_paid pe
  · exact s154_4_paid pe
#print axioms paid154
def s155_0 := job155.block.steps[0]'(by decide +kernel)
def caps155_0 : List (ℕ×ℕ) := [(21,7)]
theorem s155_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_0 := ClosedCusp.Dyadic250.Wheel.B155S0.paid

def s155_1 := job155.block.steps[1]'(by decide +kernel)
theorem s155_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_1 := Bank293Row250.Collected.Block155.K1.paid
def s155_2 := job155.block.steps[2]'(by decide +kernel)
theorem s155_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_2 := ClosedCusp.Dyadic250.Wheel.B155S2.paid

def s155_3 := job155.block.steps[3]'(by decide +kernel)
theorem s155_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_3 := ClosedCusp.Dyadic250.Wheel.B155S3.paid

def s155_4 := job155.block.steps[4]'(by decide +kernel)
theorem s155_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_4 := ClosedCusp.Dyadic250.Wheel.B155S4.paid

def s155_5 := job155.block.steps[5]'(by decide +kernel)
def caps155_5 : List (ℕ×ℕ) := [(21,7)]
theorem s155_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job155 s155_5 := ClosedCusp.Dyadic250.Wheel.B155S5.paid

theorem paid155 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job155.block.steps, PrimeHeightJob r job155 s := by
  intro s hs
  change s∈[s155_0,s155_1,s155_2,s155_3,s155_4,s155_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s155_0_paid pe
  · exact s155_1_paid pe
  · exact s155_2_paid pe
  · exact s155_3_paid pe
  · exact s155_4_paid pe
  · exact s155_5_paid pe
#print axioms paid155
def s156_0 := job156.block.steps[0]'(by decide +kernel)
theorem s156_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_0 := ClosedCusp.Dyadic250.Wheel.B156S0.paid

def s156_1 := job156.block.steps[1]'(by decide +kernel)
def caps156_1 : List (ℕ×ℕ) := [(14,5)]
theorem s156_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_1 := ClosedCusp.Dyadic250.Wheel.B156S1.paid

def s156_2 := job156.block.steps[2]'(by decide +kernel)
def caps156_2 : List (ℕ×ℕ) := [(13,5)]
theorem s156_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_2 := ClosedCusp.Dyadic250.Wheel.B156S2.paid

def s156_3 := job156.block.steps[3]'(by decide +kernel)
def caps156_3 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s156_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_3 := by
  have sub : caps156_3 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps156_3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 254 rfl .leaf job156 s156_3 rfl (by decide +kernel) (by decide +kernel)
def s156_4 := job156.block.steps[4]'(by decide +kernel)
theorem s156_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job156 s156_4 := by
  have src := CommonWheel250All.paid (156,4) (by decide +kernel) ActualS8Row250.job156 (ActualS8Row250.job156.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid156 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job156.block.steps, PrimeHeightJob r job156 s := by
  intro s hs
  change s∈[s156_0,s156_1,s156_2,s156_3,s156_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s156_0_paid pe
  · exact s156_1_paid pe
  · exact s156_2_paid pe
  · exact s156_3_paid pe
  · exact s156_4_paid pe
#print axioms paid156
def s157_0 := job157.block.steps[0]'(by decide +kernel)
theorem s157_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_0 := by
  have src := CommonWheel250All.paid (157,0) (by decide +kernel) ActualS8Row250.job157 (ActualS8Row250.job157.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s157_1 := job157.block.steps[1]'(by decide +kernel)
theorem s157_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_1 := by
  have src := CommonWheel250All.paid (157,1) (by decide +kernel) ActualS8Row250.job157 (ActualS8Row250.job157.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s157_2 := job157.block.steps[2]'(by decide +kernel)
theorem s157_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_2 := by
  have src := CommonWheel250All.paid (157,2) (by decide +kernel) ActualS8Row250.job157 (ActualS8Row250.job157.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s157_3 := job157.block.steps[3]'(by decide +kernel)
theorem s157_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_3 := by
  have src := CommonWheel250All.paid (157,3) (by decide +kernel) ActualS8Row250.job157 (ActualS8Row250.job157.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s157_4 := job157.block.steps[4]'(by decide +kernel)
theorem s157_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job157 s157_4 := by
  have src := CommonWheel250All.paid (157,4) (by decide +kernel) ActualS8Row250.job157 (ActualS8Row250.job157.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid157 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job157.block.steps, PrimeHeightJob r job157 s := by
  intro s hs
  change s∈[s157_0,s157_1,s157_2,s157_3,s157_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s157_0_paid pe
  · exact s157_1_paid pe
  · exact s157_2_paid pe
  · exact s157_3_paid pe
  · exact s157_4_paid pe
#print axioms paid157
end
end ClosedCusp.Dyadic250.Exec
