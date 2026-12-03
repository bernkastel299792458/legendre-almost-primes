import S8.RealRows.Dyadic240Plan
import S8.RealRows.Bank293Row240Block0
import S8.RealRows.Bank293Row240Block1
import RowWheel
import S9High.Substep
import S8.RealRows.Bank293Row240Block2
import S8.RealRows.CommonWheel240All
import S8.RealRows.Bank293Row240Block3
import CapsGroup97
import Caps67u4
import Caps67u1
import CapsGroup127
import S8.RealRows.Bank293Row240Block4
import CapsGroup109
import S8.RealRows.Dyadic240Wheel200
namespace ClosedCusp.Dyadic240.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s88_0 := job88.block.steps[0]'(by decide +kernel)
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := ClosedCusp.Dyadic240.Wheel.B88S0.paid

def s88_1 := job88.block.steps[1]'(by decide +kernel)
theorem s88_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := ClosedCusp.Dyadic240.Wheel.B88S1.paid

def s88_2 := job88.block.steps[2]'(by decide +kernel)
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := ClosedCusp.Dyadic240.Wheel.B88S2.paid

def s88_3 := job88.block.steps[3]'(by decide +kernel)
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := ClosedCusp.Dyadic240.Wheel.B88S3.paid

def s88_4 := job88.block.steps[4]'(by decide +kernel)
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := ClosedCusp.Dyadic240.Wheel.B88S4.paid

def s88_5 := job88.block.steps[5]'(by decide +kernel)
theorem s88_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_5 := ClosedCusp.Dyadic240.Wheel.B88S5.paid

theorem paid88 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job88.block.steps, PrimeHeightJob r job88 s := by
  intro s hs
  change s∈[s88_0,s88_1,s88_2,s88_3,s88_4,s88_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s88_0_paid pe
  · exact s88_1_paid pe
  · exact s88_2_paid pe
  · exact s88_3_paid pe
  · exact s88_4_paid pe
  · exact s88_5_paid pe
#print axioms paid88
def s89_0 := job89.block.steps[0]'(by decide +kernel)
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := ClosedCusp.Dyadic240.Wheel.B89S0.paid

def s89_1 := job89.block.steps[1]'(by decide +kernel)
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := ClosedCusp.Dyadic240.Wheel.B89S1.paid

def s89_2 := job89.block.steps[2]'(by decide +kernel)
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := by
  have src := CommonWheel240All.paid (89,2) (by decide +kernel) ActualS8Row240.job89 (ActualS8Row240.job89.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s89_3 := job89.block.steps[3]'(by decide +kernel)
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := ClosedCusp.Dyadic240.Wheel.B89S3.paid

def s89_4 := job89.block.steps[4]'(by decide +kernel)
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := ClosedCusp.Dyadic240.Wheel.B89S4.paid

def s89_5 := job89.block.steps[5]'(by decide +kernel)
theorem s89_5_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := ClosedCusp.Dyadic240.Wheel.B89S5.paid

def s89_6 := job89.block.steps[6]'(by decide +kernel)
theorem s89_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_6 := ClosedCusp.Dyadic240.Wheel.B89S6.paid

def s89_7 := job89.block.steps[7]'(by decide +kernel)
theorem s89_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_7 := ClosedCusp.Dyadic240.Wheel.B89S7.paid

def s89_8 := job89.block.steps[8]'(by decide +kernel)
theorem s89_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_8 := ClosedCusp.Dyadic240.Wheel.B89S8.paid

theorem paid89 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job89.block.steps, PrimeHeightJob r job89 s := by
  intro s hs
  change s∈[s89_0,s89_1,s89_2,s89_3,s89_4,s89_5,s89_6,s89_7,s89_8] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s89_0_paid pe
  · exact s89_1_paid pe
  · exact s89_2_paid pe
  · exact s89_3_paid pe
  · exact s89_4_paid pe
  · exact s89_5_paid pe
  · exact s89_6_paid pe
  · exact s89_7_paid pe
  · exact s89_8_paid pe
#print axioms paid89
def s90_0 := job90.block.steps[0]'(by decide +kernel)
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := ClosedCusp.Dyadic240.Wheel.B90S0.paid

def s90_1 := job90.block.steps[1]'(by decide +kernel)
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := ClosedCusp.Dyadic240.Wheel.B90S1.paid

def s90_2 := job90.block.steps[2]'(by decide +kernel)
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := ClosedCusp.Dyadic240.Wheel.B90S2.paid

def s90_3 := job90.block.steps[3]'(by decide +kernel)
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := ClosedCusp.Dyadic240.Wheel.B90S3.paid

def s90_4 := job90.block.steps[4]'(by decide +kernel)
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := by
  have src := CommonWheel240All.paid (90,4) (by decide +kernel) ActualS8Row240.job90 (ActualS8Row240.job90.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s90_5 := job90.block.steps[5]'(by decide +kernel)
theorem s90_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_5 := by
  have src := CommonWheel240All.paid (90,5) (by decide +kernel) ActualS8Row240.job90 (ActualS8Row240.job90.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
def caps91_0 : List (ℕ×ℕ) := [(1958,340),(1988,345),(2010,350),(2034,354),(2064,358),(2086,361),(2116,364),(2120,365),(2154,370),(2190,376),(2246,383),(2288,389)]
theorem s91_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_0 := by
  have sub : caps91_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab .leaf .leaf) job91 s91_0 rfl (by decide +kernel) (by decide +kernel)
def s91_1 := job91.block.steps[1]'(by decide +kernel)
def caps91_1 : List (ℕ×ℕ) := [(1896,331),(1922,334),(1956,339),(1988,345),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2064,358),(2086,361),(2120,365),(2154,370),(2178,374)]
theorem s91_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_1 := by
  have sub : caps91_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab .leaf .leaf) job91 s91_1 rfl (by decide +kernel) (by decide +kernel)
def s91_2 := job91.block.steps[2]'(by decide +kernel)
def caps91_2 : List (ℕ×ℕ) := [(1850,323),(1876,327),(1896,331),(1932,335),(1958,340),(1962,341),(1970,343),(1988,345),(1992,346),(2000,348),(2010,350),(2020,352),(2034,354),(2050,356),(2072,359),(2102,363),(2120,365)]
theorem s91_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_2 := by
  have sub : caps91_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab .leaf .leaf) job91 s91_2 rfl (by decide +kernel) (by decide +kernel)
def s91_3 := job91.block.steps[3]'(by decide +kernel)
def caps91_3 : List (ℕ×ℕ) := [(1770,309),(1784,313),(1802,314),(1812,316),(1816,317),(1828,320),(1850,323),(1854,324),(1855,325),(1872,326),(1876,327),(1890,329),(1896,331),(1902,333),(1919,334),(1940,337),(1944,338),(1947,339),(1958,340),(1962,341),(1966,342),(1970,343),(1982,344),(1984,345),(1994,347),(2004,349),(2010,350),(2016,351),(2024,353),(2034,354),(2050,356),(2064,358)]
theorem s91_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_3 := by
  have sub : caps91_3 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_3.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job91 s91_3 rfl (by decide +kernel) (by decide +kernel)
def s91_4 := job91.block.steps[4]'(by decide +kernel)
def caps91_4 : List (ℕ×ℕ) := [(1742,304),(1770,309),(1782,312),(1797,314),(1806,315),(1824,319),(1828,320),(1832,322),(1850,323),(1872,326),(1882,328),(1892,330),(1898,332),(1902,333),(1922,334),(1940,337),(1957,340)]
theorem s91_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job91 s91_4 := by
  have sub : caps91_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps91_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 244 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job91 s91_4 rfl (by decide +kernel) (by decide +kernel)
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
end
end ClosedCusp.Dyadic240.Exec
