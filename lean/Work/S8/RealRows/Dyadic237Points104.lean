import S8.RealRows.Dyadic237Plan
import S8.RealRows.Funded237
import RowWheel
import S8.RealRows.CommonWheel237All
import S8.RealRows.Dyadic237Wheel240
namespace ClosedCusp.Dyadic237.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s104_0 := job104.block.steps[0]'(by decide +kernel)
theorem s104_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_0 := by
  have src := CommonWheel237All.paid (104,0) (by decide +kernel) ActualS8Row237.job104 (ActualS8Row237.job104.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s104_1 := job104.block.steps[1]'(by decide +kernel)
theorem s104_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_1 := by
  have src := CommonWheel237All.paid (104,1) (by decide +kernel) ActualS8Row237.job104 (ActualS8Row237.job104.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s104_2 := job104.block.steps[2]'(by decide +kernel)
theorem s104_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_2 := by
  have src := CommonWheel237All.paid (104,2) (by decide +kernel) ActualS8Row237.job104 (ActualS8Row237.job104.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s104_3 := job104.block.steps[3]'(by decide +kernel)
theorem s104_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_3 := by
  have src := CommonWheel237All.paid (104,3) (by decide +kernel) ActualS8Row237.job104 (ActualS8Row237.job104.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s104_4 := job104.block.steps[4]'(by decide +kernel)
theorem s104_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job104 s104_4 := by
  have src := CommonWheel237All.paid (104,4) (by decide +kernel) ActualS8Row237.job104 (ActualS8Row237.job104.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s105_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_0 := by
  have src := CommonWheel237All.paid (105,0) (by decide +kernel) ActualS8Row237.job105 (ActualS8Row237.job105.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s105_1 := job105.block.steps[1]'(by decide +kernel)
theorem s105_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_1 := ClosedCusp.Dyadic237.Wheel.B105S1.paid

def s105_2 := job105.block.steps[2]'(by decide +kernel)
theorem s105_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_2 := ClosedCusp.Dyadic237.Wheel.B105S2.paid

def s105_3 := job105.block.steps[3]'(by decide +kernel)
theorem s105_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_3 := ClosedCusp.Dyadic237.Wheel.B105S3.paid

def s105_4 := job105.block.steps[4]'(by decide +kernel)
theorem s105_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_4 := by
  have src := CommonWheel237All.paid (105,4) (by decide +kernel) ActualS8Row237.job105 (ActualS8Row237.job105.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s105_5 := job105.block.steps[5]'(by decide +kernel)
theorem s105_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job105 s105_5 := by
  have src := CommonWheel237All.paid (105,5) (by decide +kernel) ActualS8Row237.job105 (ActualS8Row237.job105.block.steps[5]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel237All.paid (106,0) (by decide +kernel) ActualS8Row237.job106 (ActualS8Row237.job106.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s106_1 := job106.block.steps[1]'(by decide +kernel)
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 := by
  have src := CommonWheel237All.paid (106,1) (by decide +kernel) ActualS8Row237.job106 (ActualS8Row237.job106.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s106_2 := job106.block.steps[2]'(by decide +kernel)
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 := by
  have src := CommonWheel237All.paid (106,2) (by decide +kernel) ActualS8Row237.job106 (ActualS8Row237.job106.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s106_3 := job106.block.steps[3]'(by decide +kernel)
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 := by
  have src := CommonWheel237All.paid (106,3) (by decide +kernel) ActualS8Row237.job106 (ActualS8Row237.job106.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s106_4 := job106.block.steps[4]'(by decide +kernel)
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 := by
  have src := CommonWheel237All.paid (106,4) (by decide +kernel) ActualS8Row237.job106 (ActualS8Row237.job106.block.steps[4]'(by decide +kernel)) rfl rfl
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
def s107_0 := job107.block.steps[0]'(by decide +kernel)
theorem s107_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_0 := by
  have src := CommonWheel237All.paid (107,0) (by decide +kernel) ActualS8Row237.job107 (ActualS8Row237.job107.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s107_1 := job107.block.steps[1]'(by decide +kernel)
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 := by
  have src := CommonWheel237All.paid (107,1) (by decide +kernel) ActualS8Row237.job107 (ActualS8Row237.job107.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s107_2 := job107.block.steps[2]'(by decide +kernel)
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 := by
  have src := CommonWheel237All.paid (107,2) (by decide +kernel) ActualS8Row237.job107 (ActualS8Row237.job107.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s107_3 := job107.block.steps[3]'(by decide +kernel)
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 := by
  have src := CommonWheel237All.paid (107,3) (by decide +kernel) ActualS8Row237.job107 (ActualS8Row237.job107.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s107_4 := job107.block.steps[4]'(by decide +kernel)
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 := by
  have src := CommonWheel237All.paid (107,4) (by decide +kernel) ActualS8Row237.job107 (ActualS8Row237.job107.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s107_5 := job107.block.steps[5]'(by decide +kernel)
theorem s107_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_5 := ClosedCusp.Dyadic237.Wheel.B107S5.paid

theorem paid107 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job107.block.steps, PrimeHeightJob r job107 s := by
  intro s hs
  change s∈[s107_0,s107_1,s107_2,s107_3,s107_4,s107_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s107_0_paid pe
  · exact s107_1_paid pe
  · exact s107_2_paid pe
  · exact s107_3_paid pe
  · exact s107_4_paid pe
  · exact s107_5_paid pe
#print axioms paid107
end
end ClosedCusp.Dyadic237.Exec
