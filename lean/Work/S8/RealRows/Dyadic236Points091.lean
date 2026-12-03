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
def s91_0 := job91.block.steps[0]'(by decide +kernel)
def caps91_0 : List (ℕ×ℕ) := [(1760,307),(1806,315),(1850,323),(1853,324)]
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := ClosedCusp.Dyadic236.Wheel.B91S0.paid

def s91_1 := job91.block.steps[1]'(by decide +kernel)
def caps91_1 : List (ℕ×ℕ) := [(1682,294),(1692,296),(1696,297),(1700,298),(1706,299),(1722,300),(1730,302),(1734,303),(1742,304),(1756,306),(1764,308),(1767,309)]
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := by
  have sub : caps91_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_1 rfl (by decide +kernel) (by decide +kernel)
def s91_2 := job91.block.steps[2]'(by decide +kernel)
def caps91_2 : List (ℕ×ℕ) := [(1630,287),(1636,288),(1650,289),(1662,291),(1680,293),(1688,295),(1696,297),(1706,299),(1722,300)]
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := by
  have sub : caps91_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 237 rfl (.slab .leaf .leaf) job91 s91_2 rfl (by decide +kernel) (by decide +kernel)
def s91_3 := job91.block.steps[3]'(by decide +kernel)
def caps91_3 : List (ℕ×ℕ) := [(1572,279),(1602,283),(1650,289),(1680,293)]
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := ClosedCusp.Dyadic236.Wheel.B91S3.paid

def s91_4 := job91.block.steps[4]'(by decide +kernel)
def caps91_4 : List (ℕ×ℕ) := [(1546,274),(1572,279),(1594,283)]
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := ClosedCusp.Dyadic236.Wheel.B91S4.paid

theorem paid91 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job91.block.steps, PrimeHeightJob r job91 s := by
  intro s hs
  change s∈[s91_0,s91_1,s91_2,s91_3,s91_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s91_0_paid pe
  · exact s91_1_paid pe
  · exact s91_2_paid pe
  · exact s91_3_paid pe
  · exact s91_4_paid pe
#print axioms paid91
def s92_0 := job92.block.steps[0]'(by decide +kernel)
def caps92_0 : List (ℕ×ℕ) := [(1500,262),(1535,267),(1542,273),(1552,275),(1562,276),(1568,278)]
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := ClosedCusp.Dyadic236.Wheel.B92S0.paid

def s92_1 := job92.block.steps[1]'(by decide +kernel)
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have src := CommonWheel236All.paid (92,1) (by decide +kernel) ActualS8Row236.job92 (ActualS8Row236.job92.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s92_2 := job92.block.steps[2]'(by decide +kernel)
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := ClosedCusp.Dyadic236.Wheel.B92S2.paid

def s92_3 := job92.block.steps[3]'(by decide +kernel)
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := ClosedCusp.Dyadic236.Wheel.B92S3.paid

def s92_4 := job92.block.steps[4]'(by decide +kernel)
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := ClosedCusp.Dyadic236.Wheel.B92S4.paid

theorem paid92 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job92.block.steps, PrimeHeightJob r job92 s := by
  intro s hs
  change s∈[s92_0,s92_1,s92_2,s92_3,s92_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s92_0_paid pe
  · exact s92_1_paid pe
  · exact s92_2_paid pe
  · exact s92_3_paid pe
  · exact s92_4_paid pe
#print axioms paid92
def s93_0 := job93.block.steps[0]'(by decide +kernel)
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := ClosedCusp.Dyadic236.Wheel.B93S0.paid

def s93_1 := job93.block.steps[1]'(by decide +kernel)
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := ClosedCusp.Dyadic236.Wheel.B93S1.paid

def s93_2 := job93.block.steps[2]'(by decide +kernel)
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := ClosedCusp.Dyadic236.Wheel.B93S2.paid

def s93_3 := job93.block.steps[3]'(by decide +kernel)
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := by
  have src := CommonWheel236All.paid (93,3) (by decide +kernel) ActualS8Row236.job93 (ActualS8Row236.job93.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s93_4 := job93.block.steps[4]'(by decide +kernel)
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := by
  have src := CommonWheel236All.paid (93,4) (by decide +kernel) ActualS8Row236.job93 (ActualS8Row236.job93.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
theorem paid93 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job93.block.steps, PrimeHeightJob r job93 s := by
  intro s hs
  change s∈[s93_0,s93_1,s93_2,s93_3,s93_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s93_0_paid pe
  · exact s93_1_paid pe
  · exact s93_2_paid pe
  · exact s93_3_paid pe
  · exact s93_4_paid pe
#print axioms paid93
def s94_0 := job94.block.steps[0]'(by decide +kernel)
theorem s94_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_0 := by
  have src := CommonWheel236All.paid (94,0) (by decide +kernel) ActualS8Row236.job94 (ActualS8Row236.job94.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s94_1 := job94.block.steps[1]'(by decide +kernel)
theorem s94_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_1 := by
  have src := CommonWheel236All.paid (94,1) (by decide +kernel) ActualS8Row236.job94 (ActualS8Row236.job94.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s94_2 := job94.block.steps[2]'(by decide +kernel)
theorem s94_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_2 := by
  have src := CommonWheel236All.paid (94,2) (by decide +kernel) ActualS8Row236.job94 (ActualS8Row236.job94.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s94_3 := job94.block.steps[3]'(by decide +kernel)
theorem s94_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_3 := by
  have src := CommonWheel236All.paid (94,3) (by decide +kernel) ActualS8Row236.job94 (ActualS8Row236.job94.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s94_4 := job94.block.steps[4]'(by decide +kernel)
theorem s94_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_4 := ClosedCusp.Dyadic236.Wheel.B94S4.paid

def s94_5 := job94.block.steps[5]'(by decide +kernel)
theorem s94_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job94 s94_5 := ClosedCusp.Dyadic236.Wheel.B94S5.paid

theorem paid94 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job94.block.steps, PrimeHeightJob r job94 s := by
  intro s hs
  change s∈[s94_0,s94_1,s94_2,s94_3,s94_4,s94_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s94_0_paid pe
  · exact s94_1_paid pe
  · exact s94_2_paid pe
  · exact s94_3_paid pe
  · exact s94_4_paid pe
  · exact s94_5_paid pe
#print axioms paid94
end
end ClosedCusp.Dyadic236.Exec
