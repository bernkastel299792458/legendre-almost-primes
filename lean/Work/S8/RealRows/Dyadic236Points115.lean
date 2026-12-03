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
def s115_0 := job115.block.steps[0]'(by decide +kernel)
theorem s115_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_0 := Bank293Row236.Collected.Block115.K0.paid
def s115_1 := job115.block.steps[1]'(by decide +kernel)
theorem s115_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_1 := Bank293Row236.Collected.Block115.K1.paid
def s115_2 := job115.block.steps[2]'(by decide +kernel)
theorem s115_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_2 := Bank293Row236.Collected.Block115.K2.paid
def s115_3 := job115.block.steps[3]'(by decide +kernel)
theorem s115_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_3 := Bank293Row236.Collected.Block115.K3.paid
def s115_4 := job115.block.steps[4]'(by decide +kernel)
theorem s115_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job115 s115_4 := Bank293Row236.Collected.Block115.K4.paid
theorem paid115 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job115.block.steps, PrimeHeightJob r job115 s := by
  intro s hs
  change s∈[s115_0,s115_1,s115_2,s115_3,s115_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s115_0_paid pe
  · exact s115_1_paid pe
  · exact s115_2_paid pe
  · exact s115_3_paid pe
  · exact s115_4_paid pe
#print axioms paid115
def s116_0 := job116.block.steps[0]'(by decide +kernel)
theorem s116_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_0 := Bank293Row236.Collected.Block116.K0.paid
def s116_1 := job116.block.steps[1]'(by decide +kernel)
theorem s116_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_1 := Bank293Row236.Collected.Block116.K1.paid
def s116_2 := job116.block.steps[2]'(by decide +kernel)
theorem s116_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_2 := Bank293Row236.Collected.Block116.K2.paid
def s116_3 := job116.block.steps[3]'(by decide +kernel)
theorem s116_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_3 := Bank293Row236.Collected.Block116.K3.paid
def s116_4 := job116.block.steps[4]'(by decide +kernel)
theorem s116_4_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_4 := Bank293Row236.Collected.Block116.K4.paid
def s116_5 := job116.block.steps[5]'(by decide +kernel)
def caps116_5 : List (ℕ×ℕ) := [(90,21)]
theorem s116_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job116 s116_5 := ClosedCusp.Dyadic236.Wheel.B116S5.paid

theorem paid116 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job116.block.steps, PrimeHeightJob r job116 s := by
  intro s hs
  change s∈[s116_0,s116_1,s116_2,s116_3,s116_4,s116_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s116_0_paid pe
  · exact s116_1_paid pe
  · exact s116_2_paid pe
  · exact s116_3_paid pe
  · exact s116_4_paid pe
  · exact s116_5_paid pe
#print axioms paid116
def s117_0 := job117.block.steps[0]'(by decide +kernel)
theorem s117_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_0 := Bank293Row236.Collected.Block117.K0.paid
def s117_1 := job117.block.steps[1]'(by decide +kernel)
theorem s117_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_1 := Bank293Row236.Collected.Block117.K1.paid
def s117_2 := job117.block.steps[2]'(by decide +kernel)
theorem s117_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_2 := Bank293Row236.Collected.Block117.K2.paid
def s117_3 := job117.block.steps[3]'(by decide +kernel)
def caps117_3 : List (ℕ×ℕ) := [(22,7)]
theorem s117_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_3 := ClosedCusp.Dyadic236.Wheel.B117S3.paid

def s117_4 := job117.block.steps[4]'(by decide +kernel)
def caps117_4 : List (ℕ×ℕ) := [(21,7)]
theorem s117_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job117 s117_4 := ClosedCusp.Dyadic236.Wheel.B117S4.paid

theorem paid117 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job117.block.steps, PrimeHeightJob r job117 s := by
  intro s hs
  change s∈[s117_0,s117_1,s117_2,s117_3,s117_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s117_0_paid pe
  · exact s117_1_paid pe
  · exact s117_2_paid pe
  · exact s117_3_paid pe
  · exact s117_4_paid pe
#print axioms paid117
def s118_0 := job118.block.steps[0]'(by decide +kernel)
def caps118_0 : List (ℕ×ℕ) := [(21,7)]
theorem s118_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_0 := ClosedCusp.Dyadic236.Wheel.B118S0.paid

def s118_1 := job118.block.steps[1]'(by decide +kernel)
def caps118_1 : List (ℕ×ℕ) := [(21,7)]
theorem s118_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_1 := ClosedCusp.Dyadic236.Wheel.B118S1.paid

def s118_2 := job118.block.steps[2]'(by decide +kernel)
theorem s118_2_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_2 := Bank293Row236.Collected.Block118.K2.paid
def s118_3 := job118.block.steps[3]'(by decide +kernel)
theorem s118_3_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_3 := Bank293Row236.Collected.Block118.K3.paid
def s118_4 := job118.block.steps[4]'(by decide +kernel)
def caps118_4 : List (ℕ×ℕ) := [(21,7)]
theorem s118_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_4 := ClosedCusp.Dyadic236.Wheel.B118S4.paid

def s118_5 := job118.block.steps[5]'(by decide +kernel)
def caps118_5 : List (ℕ×ℕ) := [(21,7)]
theorem s118_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job118 s118_5 := ClosedCusp.Dyadic236.Wheel.B118S5.paid

theorem paid118 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job118.block.steps, PrimeHeightJob r job118 s := by
  intro s hs
  change s∈[s118_0,s118_1,s118_2,s118_3,s118_4,s118_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s118_0_paid pe
  · exact s118_1_paid pe
  · exact s118_2_paid pe
  · exact s118_3_paid pe
  · exact s118_4_paid pe
  · exact s118_5_paid pe
#print axioms paid118
end
end ClosedCusp.Dyadic236.Exec
