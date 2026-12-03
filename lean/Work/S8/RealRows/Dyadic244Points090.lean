import S8.RealRows.Dyadic244Plan
import S8.RealRows.Funded244
import RowWheel
import Caps67u4
import CapsGroup127
import S8.RealRows.CommonWheel244All
import Caps73u1
import Caps67u1
import CapsGroup97
import S8.RealRows.Dyadic244Wheel200
namespace ClosedCusp.Dyadic244.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s90_0 := job90.block.steps[0]'(by decide +kernel)
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := ClosedCusp.Dyadic244.Wheel.B90S0.paid

def s90_1 := job90.block.steps[1]'(by decide +kernel)
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := ClosedCusp.Dyadic244.Wheel.B90S1.paid

def s90_2 := job90.block.steps[2]'(by decide +kernel)
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := ClosedCusp.Dyadic244.Wheel.B90S2.paid

def s90_3 := job90.block.steps[3]'(by decide +kernel)
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := ClosedCusp.Dyadic244.Wheel.B90S3.paid

def s90_4 := job90.block.steps[4]'(by decide +kernel)
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := ClosedCusp.Dyadic244.Wheel.B90S4.paid

def s90_5 := job90.block.steps[5]'(by decide +kernel)
theorem s90_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_5 := ClosedCusp.Dyadic244.Wheel.B90S5.paid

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
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := ClosedCusp.Dyadic244.Wheel.B91S0.paid

def s91_1 := job91.block.steps[1]'(by decide +kernel)
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := ClosedCusp.Dyadic244.Wheel.B91S1.paid

def s91_2 := job91.block.steps[2]'(by decide +kernel)
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := by
  have src := CommonWheel244All.paid (91,2) (by decide +kernel) ActualS8Row244.job91 (ActualS8Row244.job91.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s91_3 := job91.block.steps[3]'(by decide +kernel)
def caps91_3 : List (ℕ×ℕ) := [(1982,344),(2000,348),(2016,351),(2034,354),(2060,357),(2076,360),(2100,362),(2132,367),(2148,369),(2160,371),(2194,377),(2235,382),(2255,385)]
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := by
  have sub : caps91_3 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_3.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab .leaf .leaf) job91 s91_3 rfl (by decide +kernel) (by decide +kernel)
def s91_4 := job91.block.steps[4]'(by decide +kernel)
def caps91_4 : List (ℕ×ℕ) := [(1956,339),(1988,345),(1992,346),(2004,349),(2010,350),(2020,352),(2024,353),(2034,354),(2050,356),(2072,359),(2100,362),(2132,367),(2144,369)]
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := by
  have sub : caps91_4 ⊆ Caps73u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_4.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_4 rfl (by decide +kernel) (by decide +kernel)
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
def caps92_0 : List (ℕ×ℕ) := [(1876,327),(1892,330),(1902,333),(1932,335),(1956,339),(1958,340),(1966,342),(1982,344),(1988,345),(1994,347),(2004,349),(2010,350),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363)]
theorem s92_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_0 := by
  have sub : caps92_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab .leaf .leaf) job92 s92_0 rfl (by decide +kernel) (by decide +kernel)
def s92_1 := job92.block.steps[1]'(by decide +kernel)
def caps92_1 : List (ℕ×ℕ) := [(1824,319),(1832,322),(1854,324),(1866,325),(1882,328),(1884,329),(1898,332),(1902,333),(1922,334),(1940,337),(1944,338),(1958,340),(1962,341),(1970,343),(1982,344),(1988,345),(2000,348),(2010,350),(2020,352),(2030,354)]
theorem s92_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_1 := by
  have sub : caps92_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job92 s92_1 rfl (by decide +kernel) (by decide +kernel)
def s92_2 := job92.block.steps[2]'(by decide +kernel)
def caps92_2 : List (ℕ×ℕ) := [(1802,314),(1832,322),(1876,327),(1932,335),(1982,344)]
theorem s92_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_2 := ClosedCusp.Dyadic244.Wheel.B92S2.paid

def s92_3 := job92.block.steps[3]'(by decide +kernel)
def caps92_3 : List (ℕ×ℕ) := [(1706,299),(1750,305),(1784,313),(1824,319),(1872,326),(1922,334)]
theorem s92_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_3 := ClosedCusp.Dyadic244.Wheel.B92S3.paid

def s92_4 := job92.block.steps[4]'(by decide +kernel)
def caps92_4 : List (ℕ×ℕ) := [(1630,287),(1650,289),(1680,293),(1700,298),(1722,300),(1730,302),(1742,304),(1745,305),(1760,307),(1776,311),(1784,313),(1806,315),(1824,319)]
theorem s92_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job92 s92_4 := by
  have sub : caps92_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps92_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab .leaf .leaf) job92 s92_4 rfl (by decide +kernel) (by decide +kernel)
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
def caps93_0 : List (ℕ×ℕ) := [(1590,282),(1602,283),(1610,285),(1630,287),(1652,290),(1662,291),(1680,293),(1682,294),(1692,296),(1700,298),(1722,300),(1726,301),(1730,302),(1742,304),(1764,308)]
theorem s93_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_0 := by
  have sub : caps93_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job93 s93_0 rfl (by decide +kernel) (by decide +kernel)
def s93_1 := job93.block.steps[1]'(by decide +kernel)
def caps93_1 : List (ℕ×ℕ) := [(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1630,287),(1636,288),(1652,290),(1672,292),(1680,293),(1682,294),(1692,296),(1706,299),(1722,300),(1726,301)]
theorem s93_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_1 := by
  have sub : caps93_1 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job93 s93_1 rfl (by decide +kernel) (by decide +kernel)
def s93_2 := job93.block.steps[2]'(by decide +kernel)
def caps93_2 : List (ℕ×ℕ) := [(1535,267),(1546,274),(1552,275),(1562,276),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1636,288),(1649,289),(1662,291),(1680,293)]
theorem s93_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_2 := by
  have sub : caps93_2 ⊆ Caps73u1.bounds := List.Sublist.subset ((by decide +kernel) : caps93_2.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    r context.adm context.deg 247 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job93 s93_2 rfl (by decide +kernel) (by decide +kernel)
def s93_3 := job93.block.steps[3]'(by decide +kernel)
def caps93_3 : List (ℕ×ℕ) := [(1456,253),(1490,260),(1530,266),(1542,273),(1552,275),(1566,277),(1580,280),(1590,282),(1606,284),(1630,287),(1636,288)]
theorem s93_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_3 := ClosedCusp.Dyadic244.Wheel.B93S3.paid

def s93_4 := job93.block.steps[4]'(by decide +kernel)
def caps93_4 : List (ℕ×ℕ) := [(1398,244),(1436,250),(1476,257),(1512,264),(1535,267),(1552,275)]
theorem s93_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job93 s93_4 := ClosedCusp.Dyadic244.Wheel.B93S4.paid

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
end ClosedCusp.Dyadic244.Exec
