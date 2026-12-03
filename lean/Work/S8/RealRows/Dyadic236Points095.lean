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
def s95_0 := job95.block.steps[0]'(by decide +kernel)
theorem s95_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_0 := ClosedCusp.Dyadic236.Wheel.B95S0.paid

def s95_1 := job95.block.steps[1]'(by decide +kernel)
theorem s95_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_1 := by
  have src := CommonWheel236All.paid (95,1) (by decide +kernel) ActualS8Row236.job95 (ActualS8Row236.job95.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s95_2 := job95.block.steps[2]'(by decide +kernel)
theorem s95_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_2 := by
  have src := CommonWheel236All.paid (95,2) (by decide +kernel) ActualS8Row236.job95 (ActualS8Row236.job95.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s95_3 := job95.block.steps[3]'(by decide +kernel)
theorem s95_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_3 := by
  have src := CommonWheel236All.paid (95,3) (by decide +kernel) ActualS8Row236.job95 (ActualS8Row236.job95.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s95_4 := job95.block.steps[4]'(by decide +kernel)
theorem s95_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job95 s95_4 := by
  have src := CommonWheel236All.paid (95,4) (by decide +kernel) ActualS8Row236.job95 (ActualS8Row236.job95.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid95 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job95.block.steps, PrimeHeightJob r job95 s := by
  intro s hs
  change s∈[s95_0,s95_1,s95_2,s95_3,s95_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s95_0_paid pe
  · exact s95_1_paid pe
  · exact s95_2_paid pe
  · exact s95_3_paid pe
  · exact s95_4_paid pe
#print axioms paid95
def s96_0 := job96.block.steps[0]'(by decide +kernel)
theorem s96_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_0 := ClosedCusp.Dyadic236.Wheel.B96S0.paid

def s96_1 := job96.block.steps[1]'(by decide +kernel)
theorem s96_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_1 := by
  have src := CommonWheel236All.paid (96,1) (by decide +kernel) ActualS8Row236.job96 (ActualS8Row236.job96.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s96_2 := job96.block.steps[2]'(by decide +kernel)
theorem s96_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_2 := by
  have src := CommonWheel236All.paid (96,2) (by decide +kernel) ActualS8Row236.job96 (ActualS8Row236.job96.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s96_3 := job96.block.steps[3]'(by decide +kernel)
theorem s96_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_3 := by
  have src := CommonWheel236All.paid (96,3) (by decide +kernel) ActualS8Row236.job96 (ActualS8Row236.job96.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s96_4 := job96.block.steps[4]'(by decide +kernel)
theorem s96_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_4 := by
  have src := CommonWheel236All.paid (96,4) (by decide +kernel) ActualS8Row236.job96 (ActualS8Row236.job96.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s96_5 := job96.block.steps[5]'(by decide +kernel)
theorem s96_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job96 s96_5 := by
  have src := CommonWheel236All.paid (96,5) (by decide +kernel) ActualS8Row236.job96 (ActualS8Row236.job96.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s97_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_0 := by
  have src := CommonWheel236All.paid (97,0) (by decide +kernel) ActualS8Row236.job97 (ActualS8Row236.job97.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s97_1 := job97.block.steps[1]'(by decide +kernel)
theorem s97_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_1 := by
  have src := CommonWheel236All.paid (97,1) (by decide +kernel) ActualS8Row236.job97 (ActualS8Row236.job97.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s97_2 := job97.block.steps[2]'(by decide +kernel)
theorem s97_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_2 := by
  have src := CommonWheel236All.paid (97,2) (by decide +kernel) ActualS8Row236.job97 (ActualS8Row236.job97.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s97_3 := job97.block.steps[3]'(by decide +kernel)
theorem s97_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_3 := by
  have src := CommonWheel236All.paid (97,3) (by decide +kernel) ActualS8Row236.job97 (ActualS8Row236.job97.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s97_4 := job97.block.steps[4]'(by decide +kernel)
theorem s97_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job97 s97_4 := by
  have src := CommonWheel236All.paid (97,4) (by decide +kernel) ActualS8Row236.job97 (ActualS8Row236.job97.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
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
def caps98_0 : List (ℕ×ℕ) := [(564,106),(566,107),(576,108)]
theorem s98_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_0 := by
  have sub : caps98_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps98_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job98 s98_0 rfl (by decide +kernel) (by decide +kernel)
def s98_1 := job98.block.steps[1]'(by decide +kernel)
theorem s98_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_1 := by
  have src := CommonWheel236All.paid (98,1) (by decide +kernel) ActualS8Row236.job98 (ActualS8Row236.job98.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s98_2 := job98.block.steps[2]'(by decide +kernel)
theorem s98_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_2 := by
  have src := CommonWheel236All.paid (98,2) (by decide +kernel) ActualS8Row236.job98 (ActualS8Row236.job98.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s98_3 := job98.block.steps[3]'(by decide +kernel)
theorem s98_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_3 := by
  have src := CommonWheel236All.paid (98,3) (by decide +kernel) ActualS8Row236.job98 (ActualS8Row236.job98.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s98_4 := job98.block.steps[4]'(by decide +kernel)
theorem s98_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_4 := ClosedCusp.Dyadic236.Wheel.B98S4.paid

def s98_5 := job98.block.steps[5]'(by decide +kernel)
def caps98_5 : List (ℕ×ℕ) := [(480,91),(491,93)]
theorem s98_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job98 s98_5 := ClosedCusp.Dyadic236.Wheel.B98S5.paid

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
end
end ClosedCusp.Dyadic236.Exec
