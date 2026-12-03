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
import S8.RealRows.Dyadic236Wheel240
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s103_0 := job103.block.steps[0]'(by decide +kernel)
theorem s103_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_0 := by
  have src := CommonWheel236All.paid (103,0) (by decide +kernel) ActualS8Row236.job103 (ActualS8Row236.job103.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s103_1 := job103.block.steps[1]'(by decide +kernel)
theorem s103_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_1 := ClosedCusp.Dyadic236.Wheel.B103S1.paid

def s103_2 := job103.block.steps[2]'(by decide +kernel)
theorem s103_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_2 := ClosedCusp.Dyadic236.Wheel.B103S2.paid

def s103_3 := job103.block.steps[3]'(by decide +kernel)
theorem s103_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_3 := by
  have src := CommonWheel236All.paid (103,3) (by decide +kernel) ActualS8Row236.job103 (ActualS8Row236.job103.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s103_4 := job103.block.steps[4]'(by decide +kernel)
theorem s103_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job103 s103_4 := ClosedCusp.Dyadic236.Wheel.B103S4.paid

theorem paid103 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job103.block.steps, PrimeHeightJob r job103 s := by
  intro s hs
  change s∈[s103_0,s103_1,s103_2,s103_3,s103_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s103_0_paid pe
  · exact s103_1_paid pe
  · exact s103_2_paid pe
  · exact s103_3_paid pe
  · exact s103_4_paid pe
#print axioms paid103
def s104_0 := job104.block.steps[0]'(by decide +kernel)
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 := by
  have src := CommonWheel236All.paid (104,0) (by decide +kernel) ActualS8Row236.job104 (ActualS8Row236.job104.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s104_1 := job104.block.steps[1]'(by decide +kernel)
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 := by
  have src := CommonWheel236All.paid (104,1) (by decide +kernel) ActualS8Row236.job104 (ActualS8Row236.job104.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s104_2 := job104.block.steps[2]'(by decide +kernel)
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 := by
  have src := CommonWheel236All.paid (104,2) (by decide +kernel) ActualS8Row236.job104 (ActualS8Row236.job104.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s104_3 := job104.block.steps[3]'(by decide +kernel)
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 := by
  have src := CommonWheel236All.paid (104,3) (by decide +kernel) ActualS8Row236.job104 (ActualS8Row236.job104.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s104_4 := job104.block.steps[4]'(by decide +kernel)
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 := ClosedCusp.Dyadic236.Wheel.B104S4.paid

theorem paid104 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job104.block.steps, PrimeHeightJob r job104 s := by
  intro s hs
  change s∈[s104_0,s104_1,s104_2,s104_3,s104_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s104_0_paid pe
  · exact s104_1_paid pe
  · exact s104_2_paid pe
  · exact s104_3_paid pe
  · exact s104_4_paid pe
#print axioms paid104
def s105_0 := job105.block.steps[0]'(by decide +kernel)
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 := ClosedCusp.Dyadic236.Wheel.B105S0.paid

def s105_1 := job105.block.steps[1]'(by decide +kernel)
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 := ClosedCusp.Dyadic236.Wheel.B105S1.paid

def s105_2 := job105.block.steps[2]'(by decide +kernel)
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 := ClosedCusp.Dyadic236.Wheel.B105S2.paid

def s105_3 := job105.block.steps[3]'(by decide +kernel)
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 := by
  have src := CommonWheel236All.paid (105,3) (by decide +kernel) ActualS8Row236.job105 (ActualS8Row236.job105.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s105_4 := job105.block.steps[4]'(by decide +kernel)
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 := by
  have src := CommonWheel236All.paid (105,4) (by decide +kernel) ActualS8Row236.job105 (ActualS8Row236.job105.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s105_5 := job105.block.steps[5]'(by decide +kernel)
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 := by
  have src := CommonWheel236All.paid (105,5) (by decide +kernel) ActualS8Row236.job105 (ActualS8Row236.job105.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
theorem paid105 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job105.block.steps, PrimeHeightJob r job105 s := by
  intro s hs
  change s∈[s105_0,s105_1,s105_2,s105_3,s105_4,s105_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s105_0_paid pe
  · exact s105_1_paid pe
  · exact s105_2_paid pe
  · exact s105_3_paid pe
  · exact s105_4_paid pe
  · exact s105_5_paid pe
#print axioms paid105
def s106_0 := job106.block.steps[0]'(by decide +kernel)
theorem s106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_0 := by
  have src := CommonWheel236All.paid (106,0) (by decide +kernel) ActualS8Row236.job106 (ActualS8Row236.job106.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s106_1 := job106.block.steps[1]'(by decide +kernel)
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 := by
  have src := CommonWheel236All.paid (106,1) (by decide +kernel) ActualS8Row236.job106 (ActualS8Row236.job106.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s106_2 := job106.block.steps[2]'(by decide +kernel)
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 := by
  have src := CommonWheel236All.paid (106,2) (by decide +kernel) ActualS8Row236.job106 (ActualS8Row236.job106.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s106_3 := job106.block.steps[3]'(by decide +kernel)
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 := by
  have src := CommonWheel236All.paid (106,3) (by decide +kernel) ActualS8Row236.job106 (ActualS8Row236.job106.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s106_4 := job106.block.steps[4]'(by decide +kernel)
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 := by
  have src := CommonWheel236All.paid (106,4) (by decide +kernel) ActualS8Row236.job106 (ActualS8Row236.job106.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid106 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job106.block.steps, PrimeHeightJob r job106 s := by
  intro s hs
  change s∈[s106_0,s106_1,s106_2,s106_3,s106_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s106_0_paid pe
  · exact s106_1_paid pe
  · exact s106_2_paid pe
  · exact s106_3_paid pe
  · exact s106_4_paid pe
#print axioms paid106
end
end ClosedCusp.Dyadic236.Exec
