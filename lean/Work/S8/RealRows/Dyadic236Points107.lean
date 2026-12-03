import S8.RealRows.Dyadic236Plan
import S8.RealRows.Bank293Row236Block0
import S8.RealRows.Bank293Row236Block1
import RowWheel
import S9High.Substep
import CapsGroup127
import CapsGroup113
import CapsGroup109
import Caps73u10
import CapsGroup97
import Caps73u4
import Caps67u4
import S8.RealRows.Bank293Row236Block2
import S8.RealRows.CommonWheel236All
import Caps67u1
import S8.RealRows.Dyadic236Wheel240
namespace ClosedCusp.Dyadic236.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s107_0 := job107.block.steps[0]'(by decide +kernel)
theorem s107_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_0 := by
  have src := CommonWheel236All.paid (107,0) (by decide +kernel) ActualS8Row236.job107 (ActualS8Row236.job107.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s107_1 := job107.block.steps[1]'(by decide +kernel)
theorem s107_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_1 := by
  have src := CommonWheel236All.paid (107,1) (by decide +kernel) ActualS8Row236.job107 (ActualS8Row236.job107.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s107_2 := job107.block.steps[2]'(by decide +kernel)
theorem s107_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_2 := by
  have src := CommonWheel236All.paid (107,2) (by decide +kernel) ActualS8Row236.job107 (ActualS8Row236.job107.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s107_3 := job107.block.steps[3]'(by decide +kernel)
theorem s107_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_3 := by
  have src := CommonWheel236All.paid (107,3) (by decide +kernel) ActualS8Row236.job107 (ActualS8Row236.job107.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s107_4 := job107.block.steps[4]'(by decide +kernel)
theorem s107_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_4 := ClosedCusp.Dyadic236.Wheel.B107S4.paid

def s107_5 := job107.block.steps[5]'(by decide +kernel)
theorem s107_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job107 s107_5 := ClosedCusp.Dyadic236.Wheel.B107S5.paid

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
theorem s108_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_0 := ClosedCusp.Dyadic236.Wheel.B108S0.paid

def s108_1 := job108.block.steps[1]'(by decide +kernel)
theorem s108_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_1 := by
  have src := CommonWheel236All.paid (108,1) (by decide +kernel) ActualS8Row236.job108 (ActualS8Row236.job108.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s108_2 := job108.block.steps[2]'(by decide +kernel)
theorem s108_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_2 := ClosedCusp.Dyadic236.Wheel.B108S2.paid

def s108_3 := job108.block.steps[3]'(by decide +kernel)
def caps108_3 : List (ℕ×ℕ) := [(94,22),(100,23)]
theorem s108_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_3 := ClosedCusp.Dyadic236.Wheel.B108S3.paid

def s108_4 := job108.block.steps[4]'(by decide +kernel)
def caps108_4 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem s108_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job108 s108_4 := ClosedCusp.Dyadic236.Wheel.B108S4.paid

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
def caps109_0 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem s109_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_0 := ClosedCusp.Dyadic236.Wheel.B109S0.paid

def s109_1 := job109.block.steps[1]'(by decide +kernel)
theorem s109_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_1 := ClosedCusp.Dyadic236.Wheel.B109S1.paid

def s109_2 := job109.block.steps[2]'(by decide +kernel)
def caps109_2 : List (ℕ×ℕ) := [(90,21)]
theorem s109_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_2 := ClosedCusp.Dyadic236.Wheel.B109S2.paid

def s109_3 := job109.block.steps[3]'(by decide +kernel)
def caps109_3 : List (ℕ×ℕ) := [(90,21)]
theorem s109_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_3 := ClosedCusp.Dyadic236.Wheel.B109S3.paid

def s109_4 := job109.block.steps[4]'(by decide +kernel)
def caps109_4 : List (ℕ×ℕ) := [(90,21)]
theorem s109_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_4 := ClosedCusp.Dyadic236.Wheel.B109S4.paid

def s109_5 := job109.block.steps[5]'(by decide +kernel)
def caps109_5 : List (ℕ×ℕ) := [(90,21)]
theorem s109_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job109 s109_5 := ClosedCusp.Dyadic236.Wheel.B109S5.paid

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
def s110_0 := job110.block.steps[0]'(by decide +kernel)
theorem s110_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_0 := Bank293Row236.Collected.Block110.K0.paid
def s110_1 := job110.block.steps[1]'(by decide +kernel)
theorem s110_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_1 := Bank293Row236.Collected.Block110.K1.paid
def s110_2 := job110.block.steps[2]'(by decide +kernel)
theorem s110_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_2 := Bank293Row236.Collected.Block110.K2.paid
def s110_3 := job110.block.steps[3]'(by decide +kernel)
theorem s110_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_3 := Bank293Row236.Collected.Block110.K3.paid
def s110_4 := job110.block.steps[4]'(by decide +kernel)
theorem s110_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_4 := Bank293Row236.Collected.Block110.K4.paid
theorem paid110 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job110.block.steps, PrimeHeightJob r job110 s := by
  intro s hs
  change s∈[s110_0,s110_1,s110_2,s110_3,s110_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s110_0_paid pe
  · exact s110_1_paid pe
  · exact s110_2_paid pe
  · exact s110_3_paid pe
  · exact s110_4_paid pe
#print axioms paid110
end
end ClosedCusp.Dyadic236.Exec
