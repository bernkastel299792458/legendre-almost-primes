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
import S8.RealRows.Dyadic250Wheel280
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s146_0 := job146.block.steps[0]'(by decide +kernel)
theorem s146_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_0 := Bank293Row250.Collected.Block146.K0.paid
def s146_1 := job146.block.steps[1]'(by decide +kernel)
theorem s146_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_1 := Bank293Row250.Collected.Block146.K1.paid
def s146_2 := job146.block.steps[2]'(by decide +kernel)
theorem s146_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_2 := Bank293Row250.Collected.Block146.K2.paid
def s146_3 := job146.block.steps[3]'(by decide +kernel)
theorem s146_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_3 := Bank293Row250.Collected.Block146.K3.paid
def s146_4 := job146.block.steps[4]'(by decide +kernel)
theorem s146_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job146 s146_4 := ClosedCusp.Dyadic250.Wheel.B146S4.paid

theorem paid146 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job146.block.steps, PrimeHeightJob r job146 s := by
  intro s hs
  change s∈[s146_0,s146_1,s146_2,s146_3,s146_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s146_0_paid pe
  · exact s146_1_paid pe
  · exact s146_2_paid pe
  · exact s146_3_paid pe
  · exact s146_4_paid pe
#print axioms paid146
def s147_0 := job147.block.steps[0]'(by decide +kernel)
theorem s147_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_0 := Bank293Row250.Collected.Block147.K0.paid
def s147_1 := job147.block.steps[1]'(by decide +kernel)
theorem s147_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_1 := Bank293Row250.Collected.Block147.K1.paid
def s147_2 := job147.block.steps[2]'(by decide +kernel)
theorem s147_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_2 := ClosedCusp.Dyadic250.Wheel.B147S2.paid

def s147_3 := job147.block.steps[3]'(by decide +kernel)
theorem s147_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_3 := ClosedCusp.Dyadic250.Wheel.B147S3.paid

def s147_4 := job147.block.steps[4]'(by decide +kernel)
theorem s147_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job147 s147_4 := Bank293Row250.Collected.Block147.K4.paid
theorem paid147 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job147.block.steps, PrimeHeightJob r job147 s := by
  intro s hs
  change s∈[s147_0,s147_1,s147_2,s147_3,s147_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s147_0_paid pe
  · exact s147_1_paid pe
  · exact s147_2_paid pe
  · exact s147_3_paid pe
  · exact s147_4_paid pe
#print axioms paid147
def s148_0 := job148.block.steps[0]'(by decide +kernel)
def caps148_0 : List (ℕ×ℕ) := [(90,21)]
theorem s148_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_0 := ClosedCusp.Dyadic250.Wheel.B148S0.paid

def s148_1 := job148.block.steps[1]'(by decide +kernel)
theorem s148_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_1 := Bank293Row250.Collected.Block148.K1.paid
def s148_2 := job148.block.steps[2]'(by decide +kernel)
theorem s148_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_2 := ClosedCusp.Dyadic250.Wheel.B148S2.paid

def s148_3 := job148.block.steps[3]'(by decide +kernel)
theorem s148_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_3 := Bank293Row250.Collected.Block148.K3.paid
def s148_4 := job148.block.steps[4]'(by decide +kernel)
theorem s148_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_4 := Bank293Row250.Collected.Block148.K4.paid
def s148_5 := job148.block.steps[5]'(by decide +kernel)
theorem s148_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job148 s148_5 := ClosedCusp.Dyadic250.Wheel.B148S5.paid

theorem paid148 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job148.block.steps, PrimeHeightJob r job148 s := by
  intro s hs
  change s∈[s148_0,s148_1,s148_2,s148_3,s148_4,s148_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s148_0_paid pe
  · exact s148_1_paid pe
  · exact s148_2_paid pe
  · exact s148_3_paid pe
  · exact s148_4_paid pe
  · exact s148_5_paid pe
#print axioms paid148
def s149_0 := job149.block.steps[0]'(by decide +kernel)
theorem s149_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_0 := Bank293Row250.Collected.Block149.K0.paid
def s149_1 := job149.block.steps[1]'(by decide +kernel)
theorem s149_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_1 := ClosedCusp.Dyadic250.Wheel.B149S1.paid

def s149_2 := job149.block.steps[2]'(by decide +kernel)
theorem s149_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_2 := ClosedCusp.Dyadic250.Wheel.B149S2.paid

def s149_3 := job149.block.steps[3]'(by decide +kernel)
theorem s149_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_3 := Bank293Row250.Collected.Block149.K3.paid
def s149_4 := job149.block.steps[4]'(by decide +kernel)
theorem s149_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job149 s149_4 := Bank293Row250.Collected.Block149.K4.paid
theorem paid149 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job149.block.steps, PrimeHeightJob r job149 s := by
  intro s hs
  change s∈[s149_0,s149_1,s149_2,s149_3,s149_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s149_0_paid pe
  · exact s149_1_paid pe
  · exact s149_2_paid pe
  · exact s149_3_paid pe
  · exact s149_4_paid pe
#print axioms paid149
end
end ClosedCusp.Dyadic250.Exec
