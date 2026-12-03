import S8.RealRows.Dyadic247Plan
import S8.RealRows.Funded247
import RowWheel
import Caps67u4
import Caps73u4
import Caps67u1
import CapsGroup113
import S8.RealRows.CommonWheel247All
import CapsGroup127
import Caps73u1
import S8.RealRows.Dyadic247Wheel200
namespace ClosedCusp.Dyadic247.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s90_0 := job90.block.steps[0]'(by decide +kernel)
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := by
  have src := CommonWheel247All.paid (90,0) (by decide +kernel) ActualS8Row247.job90 (ActualS8Row247.job90.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s90_1 := job90.block.steps[1]'(by decide +kernel)
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := by
  have src := CommonWheel247All.paid (90,1) (by decide +kernel) ActualS8Row247.job90 (ActualS8Row247.job90.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s90_2 := job90.block.steps[2]'(by decide +kernel)
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := ClosedCusp.Dyadic247.Wheel.B90S2.paid

def s90_3 := job90.block.steps[3]'(by decide +kernel)
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := ClosedCusp.Dyadic247.Wheel.B90S3.paid

def s90_4 := job90.block.steps[4]'(by decide +kernel)
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := ClosedCusp.Dyadic247.Wheel.B90S4.paid

def s90_5 := job90.block.steps[5]'(by decide +kernel)
theorem s90_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_5 := ClosedCusp.Dyadic247.Wheel.B90S5.paid

theorem paid90 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job90.block.steps, PrimeHeightJob r job90 s := by
  intro s hs
  change s∈[s90_0,s90_1,s90_2,s90_3,s90_4,s90_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s90_0_paid pe
  · exact s90_1_paid pe
  · exact s90_2_paid pe
  · exact s90_3_paid pe
  · exact s90_4_paid pe
  · exact s90_5_paid pe
#print axioms paid90
def s91_0 := job91.block.steps[0]'(by decide +kernel)
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := by
  have src := CommonWheel247All.paid (91,0) (by decide +kernel) ActualS8Row247.job91 (ActualS8Row247.job91.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s91_1 := job91.block.steps[1]'(by decide +kernel)
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := ClosedCusp.Dyadic247.Wheel.B91S1.paid

def s91_2 := job91.block.steps[2]'(by decide +kernel)
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := ClosedCusp.Dyadic247.Wheel.B91S2.paid

def s91_3 := job91.block.steps[3]'(by decide +kernel)
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := ClosedCusp.Dyadic247.Wheel.B91S3.paid

def s91_4 := job91.block.steps[4]'(by decide +kernel)
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := ClosedCusp.Dyadic247.Wheel.B91S4.paid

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
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := by
  have src := CommonWheel247All.paid (92,0) (by decide +kernel) ActualS8Row247.job92 (ActualS8Row247.job92.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(1992,346),(2010,350),(2024,353),(2036,355),(2060,357),(2076,360),(2100,362),(2120,365),(2132,367),(2168,372),(2198,378),(2217,380)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have sub : caps92_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job92 s92_1 rfl (by decide +kernel) (by decide +kernel)
def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(1956,339),(1988,345),(2004,349),(2016,351),(2020,352),(2024,353),(2036,355),(2060,357),(2064,358),(2086,361),(2116,364),(2120,365),(2153,370)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := by
  have sub : caps92_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_2 rfl (by decide +kernel) (by decide +kernel)
def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(1832,322),(1854,324),(1876,327),(1882,328),(1896,331),(1922,334),(1932,335),(1940,337),(1956,339),(1958,340),(1962,341),(1966,342),(1970,343),(1982,344),(1988,345),(2000,348),(2004,349),(2010,350),(2020,352),(2034,354),(2036,355),(2050,356),(2072,359),(2097,362)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := by
  have sub : caps92_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_3 rfl (by decide +kernel) (by decide +kernel)
def s92_4 := job92.block.steps[4]'(by decide +kernel)
def caps92_4 : List (ℕ×ℕ) := [(1806,315),(1832,322),(1876,327),(1932,335),(1988,345)]
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := ClosedCusp.Dyadic247.Wheel.B92S4.paid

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
def caps93_0 : List (ℕ×ℕ) := [(1770,309),(1816,317),(1866,325),(1922,334)]
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := ClosedCusp.Dyadic247.Wheel.B93S0.paid

def s93_1 := job93.block.steps[1]'(by decide +kernel)
def caps93_1 : List (ℕ×ℕ) := [(1726,301),(1770,309),(1816,317),(1866,325),(1882,328)]
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := ClosedCusp.Dyadic247.Wheel.B93S1.paid

def s93_2 := job93.block.steps[2]'(by decide +kernel)
def caps93_2 : List (ℕ×ℕ) := [(1652,290),(1680,293),(1700,298),(1726,301),(1742,304),(1756,306),(1770,309),(1782,312),(1802,314),(1815,317),(1828,320),(1830,321)]
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := by
  have sub : caps93_2 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_2.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job93 s93_2 rfl (by decide +kernel) (by decide +kernel)
def s93_3 := job93.block.steps[3]'(by decide +kernel)
def caps93_3 : List (ℕ×ℕ) := [(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1607,285),(1622,286),(1630,287),(1636,288),(1650,289),(1662,291),(1672,292),(1688,295),(1700,298),(1722,300),(1742,304),(1764,308),(1782,312)]
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := by
  have sub : caps93_3 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job93 s93_3 rfl (by decide +kernel) (by decide +kernel)
def s93_4 := job93.block.steps[4]'(by decide +kernel)
def caps93_4 : List (ℕ×ℕ) := [(1526,265),(1542,273),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1607,285),(1622,286),(1650,289),(1682,294),(1688,295)]
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := by
  have sub : caps93_4 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_4.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 250 rfl (.slab .leaf .leaf) job93 s93_4 rfl (by decide +kernel) (by decide +kernel)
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
end
end ClosedCusp.Dyadic247.Exec
