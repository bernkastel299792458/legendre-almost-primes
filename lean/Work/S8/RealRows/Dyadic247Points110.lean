import S8.RealRows.Dyadic247Plan
import S8.RealRows.Bank293Row247Block0
import S8.RealRows.Bank293Row247Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row247Block2
import CapsGroup127
import CapsGroup109
import CapsGroup113
import Caps73u10
import Caps67u10
import S8.RealRows.CommonWheel247All
import Caps73u4
import Caps67u4
import CapsGroup97
import Caps67u1
import S8.RealRows.Dyadic247Wheel240
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s110_0 := job110.block.steps[0]'(by decide +kernel)
theorem s110_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_0 := by
  have src := CommonWheel247All.paid (110,0) (by decide +kernel) ActualS8Row247.job110 (ActualS8Row247.job110.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s110_1 := job110.block.steps[1]'(by decide +kernel)
def caps110_1 : List (ℕ×ℕ) := [(90,21),(94,22)]
theorem s110_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_1 := ClosedCusp.Dyadic247.Wheel.B110S1.paid

def s110_2 := job110.block.steps[2]'(by decide +kernel)
def caps110_2 : List (ℕ×ℕ) := [(90,21)]
theorem s110_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_2 := ClosedCusp.Dyadic247.Wheel.B110S2.paid

def s110_3 := job110.block.steps[3]'(by decide +kernel)
def caps110_3 : List (ℕ×ℕ) := [(90,21)]
theorem s110_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_3 := ClosedCusp.Dyadic247.Wheel.B110S3.paid

def s110_4 := job110.block.steps[4]'(by decide +kernel)
def caps110_4 : List (ℕ×ℕ) := [(90,21)]
theorem s110_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job110 s110_4 := ClosedCusp.Dyadic247.Wheel.B110S4.paid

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
def s111_0 := job111.block.steps[0]'(by decide +kernel)
theorem s111_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 := ClosedCusp.Dyadic247.Wheel.B111S0.paid

def s111_1 := job111.block.steps[1]'(by decide +kernel)
theorem s111_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 := ClosedCusp.Dyadic247.Wheel.B111S1.paid

def s111_2 := job111.block.steps[2]'(by decide +kernel)
theorem s111_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 := ClosedCusp.Dyadic247.Wheel.B111S2.paid

def s111_3 := job111.block.steps[3]'(by decide +kernel)
theorem s111_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 := Bank293Row247.Collected.Block111.K3.paid
def s111_4 := job111.block.steps[4]'(by decide +kernel)
theorem s111_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 := ClosedCusp.Dyadic247.Wheel.B111S4.paid

theorem paid111 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job111.block.steps, PrimeHeightJob r job111 s := by
  intro s hs
  change s∈[s111_0,s111_1,s111_2,s111_3,s111_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s111_0_paid pe
  · exact s111_1_paid pe
  · exact s111_2_paid pe
  · exact s111_3_paid pe
  · exact s111_4_paid pe
#print axioms paid111
def s112_0 := job112.block.steps[0]'(by decide +kernel)
theorem s112_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := Bank293Row247.Collected.Block112.K0.paid
def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := Bank293Row247.Collected.Block112.K1.paid
def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := ClosedCusp.Dyadic247.Wheel.B112S2.paid

def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := Bank293Row247.Collected.Block112.K3.paid
def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := Bank293Row247.Collected.Block112.K4.paid
theorem paid112 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job112.block.steps, PrimeHeightJob r job112 s := by
  intro s hs
  change s∈[s112_0,s112_1,s112_2,s112_3,s112_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s112_0_paid pe
  · exact s112_1_paid pe
  · exact s112_2_paid pe
  · exact s112_3_paid pe
  · exact s112_4_paid pe
#print axioms paid112
def s113_0 := job113.block.steps[0]'(by decide +kernel)
def caps113_0 : List (ℕ×ℕ) := [(90,21)]
theorem s113_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 := ClosedCusp.Dyadic247.Wheel.B113S0.paid

def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := ClosedCusp.Dyadic247.Wheel.B113S1.paid

def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := Bank293Row247.Collected.Block113.K2.paid
def s113_3 := job113.block.steps[3]'(by decide +kernel)
theorem s113_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := Bank293Row247.Collected.Block113.K3.paid
def s113_4 := job113.block.steps[4]'(by decide +kernel)
theorem s113_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := Bank293Row247.Collected.Block113.K4.paid
def s113_5 := job113.block.steps[5]'(by decide +kernel)
theorem s113_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_5 := ClosedCusp.Dyadic247.Wheel.B113S5.paid

theorem paid113 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job113.block.steps, PrimeHeightJob r job113 s := by
  intro s hs
  change s∈[s113_0,s113_1,s113_2,s113_3,s113_4,s113_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s113_0_paid pe
  · exact s113_1_paid pe
  · exact s113_2_paid pe
  · exact s113_3_paid pe
  · exact s113_4_paid pe
  · exact s113_5_paid pe
#print axioms paid113
end
end ClosedCusp.Dyadic247.Exec
