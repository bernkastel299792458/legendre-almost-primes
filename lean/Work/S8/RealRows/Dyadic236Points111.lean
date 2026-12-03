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
def s111_0 := job111.block.steps[0]'(by decide +kernel)
theorem s111_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_0 := Bank293Row236.Collected.Block111.K0.paid
def s111_1 := job111.block.steps[1]'(by decide +kernel)
theorem s111_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_1 := Bank293Row236.Collected.Block111.K1.paid
def s111_2 := job111.block.steps[2]'(by decide +kernel)
theorem s111_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_2 := Bank293Row236.Collected.Block111.K2.paid
def s111_3 := job111.block.steps[3]'(by decide +kernel)
theorem s111_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_3 := Bank293Row236.Collected.Block111.K3.paid
def s111_4 := job111.block.steps[4]'(by decide +kernel)
theorem s111_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job111 s111_4 := Bank293Row236.Collected.Block111.K4.paid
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
theorem s112_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_0 := Bank293Row236.Collected.Block112.K0.paid
def s112_1 := job112.block.steps[1]'(by decide +kernel)
theorem s112_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_1 := Bank293Row236.Collected.Block112.K1.paid
def s112_2 := job112.block.steps[2]'(by decide +kernel)
theorem s112_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_2 := Bank293Row236.Collected.Block112.K2.paid
def s112_3 := job112.block.steps[3]'(by decide +kernel)
theorem s112_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_3 := Bank293Row236.Collected.Block112.K3.paid
def s112_4 := job112.block.steps[4]'(by decide +kernel)
theorem s112_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job112 s112_4 := Bank293Row236.Collected.Block112.K4.paid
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
theorem s113_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_0 := ClosedCusp.Dyadic236.Wheel.B113S0.paid

def s113_1 := job113.block.steps[1]'(by decide +kernel)
theorem s113_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_1 := Bank293Row236.Collected.Block113.K1.paid
def s113_2 := job113.block.steps[2]'(by decide +kernel)
theorem s113_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_2 := Bank293Row236.Collected.Block113.K2.paid
def s113_3 := job113.block.steps[3]'(by decide +kernel)
theorem s113_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_3 := Bank293Row236.Collected.Block113.K3.paid
def s113_4 := job113.block.steps[4]'(by decide +kernel)
theorem s113_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_4 := Bank293Row236.Collected.Block113.K4.paid
def s113_5 := job113.block.steps[5]'(by decide +kernel)
theorem s113_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job113 s113_5 := Bank293Row236.Collected.Block113.K5.paid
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
def s114_0 := job114.block.steps[0]'(by decide +kernel)
theorem s114_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_0 := Bank293Row236.Collected.Block114.K0.paid
def s114_1 := job114.block.steps[1]'(by decide +kernel)
theorem s114_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_1 := Bank293Row236.Collected.Block114.K1.paid
def s114_2 := job114.block.steps[2]'(by decide +kernel)
theorem s114_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_2 := Bank293Row236.Collected.Block114.K2.paid
def s114_3 := job114.block.steps[3]'(by decide +kernel)
theorem s114_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_3 := Bank293Row236.Collected.Block114.K3.paid
def s114_4 := job114.block.steps[4]'(by decide +kernel)
theorem s114_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job114 s114_4 := Bank293Row236.Collected.Block114.K4.paid
theorem paid114 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job114.block.steps, PrimeHeightJob r job114 s := by
  intro s hs
  change s∈[s114_0,s114_1,s114_2,s114_3,s114_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s114_0_paid pe
  · exact s114_1_paid pe
  · exact s114_2_paid pe
  · exact s114_3_paid pe
  · exact s114_4_paid pe
#print axioms paid114
end
end ClosedCusp.Dyadic236.Exec
