import S8.RealRows.Dyadic247Plan
import S8.RealRows.Funded247
import RowWheel
import S8.RealRows.CommonWheel247All
import S8.RealRows.Dyadic247Wheel240
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s106_0 := job106.block.steps[0]'(by decide +kernel)
theorem s106_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_0 := by
  have src := CommonWheel247All.paid (106,0) (by decide +kernel) ActualS8Row247.job106 (ActualS8Row247.job106.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s106_1 := job106.block.steps[1]'(by decide +kernel)
theorem s106_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_1 := by
  have src := CommonWheel247All.paid (106,1) (by decide +kernel) ActualS8Row247.job106 (ActualS8Row247.job106.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s106_2 := job106.block.steps[2]'(by decide +kernel)
theorem s106_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_2 := ClosedCusp.Dyadic247.Wheel.B106S2.paid

def s106_3 := job106.block.steps[3]'(by decide +kernel)
theorem s106_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_3 := by
  have src := CommonWheel247All.paid (106,3) (by decide +kernel) ActualS8Row247.job106 (ActualS8Row247.job106.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s106_4 := job106.block.steps[4]'(by decide +kernel)
theorem s106_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job106 s106_4 := by
  have src := CommonWheel247All.paid (106,4) (by decide +kernel) ActualS8Row247.job106 (ActualS8Row247.job106.block.steps[4]'(by decide +kernel)) rfl rfl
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
  have src := CommonWheel247All.paid (107,0) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s107_1 := job107.block.steps[1]'(by decide +kernel)
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 := by
  have src := CommonWheel247All.paid (107,1) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s107_2 := job107.block.steps[2]'(by decide +kernel)
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 := by
  have src := CommonWheel247All.paid (107,2) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s107_3 := job107.block.steps[3]'(by decide +kernel)
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 := by
  have src := CommonWheel247All.paid (107,3) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s107_4 := job107.block.steps[4]'(by decide +kernel)
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 := by
  have src := CommonWheel247All.paid (107,4) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s107_5 := job107.block.steps[5]'(by decide +kernel)
theorem s107_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_5 := by
  have src := CommonWheel247All.paid (107,5) (by decide +kernel) ActualS8Row247.job107 (ActualS8Row247.job107.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
def s108_0 := job108.block.steps[0]'(by decide +kernel)
theorem s108_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_0 := by
  have src := CommonWheel247All.paid (108,0) (by decide +kernel) ActualS8Row247.job108 (ActualS8Row247.job108.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s108_1 := job108.block.steps[1]'(by decide +kernel)
theorem s108_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_1 := by
  have src := CommonWheel247All.paid (108,1) (by decide +kernel) ActualS8Row247.job108 (ActualS8Row247.job108.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s108_2 := job108.block.steps[2]'(by decide +kernel)
theorem s108_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_2 := by
  have src := CommonWheel247All.paid (108,2) (by decide +kernel) ActualS8Row247.job108 (ActualS8Row247.job108.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s108_3 := job108.block.steps[3]'(by decide +kernel)
theorem s108_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_3 := ClosedCusp.Dyadic247.Wheel.B108S3.paid

def s108_4 := job108.block.steps[4]'(by decide +kernel)
theorem s108_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_4 := by
  have src := CommonWheel247All.paid (108,4) (by decide +kernel) ActualS8Row247.job108 (ActualS8Row247.job108.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid108 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job108.block.steps, PrimeHeightJob r job108 s := by
  intro s hs
  change s∈[s108_0,s108_1,s108_2,s108_3,s108_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s108_0_paid pe
  · exact s108_1_paid pe
  · exact s108_2_paid pe
  · exact s108_3_paid pe
  · exact s108_4_paid pe
#print axioms paid108
def s109_0 := job109.block.steps[0]'(by decide +kernel)
theorem s109_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_0 := ClosedCusp.Dyadic247.Wheel.B109S0.paid

def s109_1 := job109.block.steps[1]'(by decide +kernel)
theorem s109_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_1 := ClosedCusp.Dyadic247.Wheel.B109S1.paid

def s109_2 := job109.block.steps[2]'(by decide +kernel)
theorem s109_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_2 := ClosedCusp.Dyadic247.Wheel.B109S2.paid

def s109_3 := job109.block.steps[3]'(by decide +kernel)
theorem s109_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_3 := ClosedCusp.Dyadic247.Wheel.B109S3.paid

def s109_4 := job109.block.steps[4]'(by decide +kernel)
theorem s109_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_4 := ClosedCusp.Dyadic247.Wheel.B109S4.paid

def s109_5 := job109.block.steps[5]'(by decide +kernel)
theorem s109_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_5 := ClosedCusp.Dyadic247.Wheel.B109S5.paid

theorem paid109 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job109.block.steps, PrimeHeightJob r job109 s := by
  intro s hs
  change s∈[s109_0,s109_1,s109_2,s109_3,s109_4,s109_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s109_0_paid pe
  · exact s109_1_paid pe
  · exact s109_2_paid pe
  · exact s109_3_paid pe
  · exact s109_4_paid pe
  · exact s109_5_paid pe
#print axioms paid109
end
end ClosedCusp.Dyadic247.Exec
