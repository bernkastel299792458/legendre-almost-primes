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
def s87_0 := job87.block.steps[0]'(by decide +kernel)
def caps87_0 : List (ℕ×ℕ) := [(4116,673),(4164,678),(4224,686),(4298,695)]
theorem s87_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_0 := ClosedCusp.Dyadic236.Wheel.B87S0.paid

def s87_1 := job87.block.steps[1]'(by decide +kernel)
theorem s87_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_1 := by
  have src := CommonWheel236All.paid (87,1) (by decide +kernel) ActualS8Row236.job87 (ActualS8Row236.job87.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s87_2 := job87.block.steps[2]'(by decide +kernel)
theorem s87_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_2 := by
  have src := CommonWheel236All.paid (87,2) (by decide +kernel) ActualS8Row236.job87 (ActualS8Row236.job87.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s87_3 := job87.block.steps[3]'(by decide +kernel)
def caps87_3 : List (ℕ×ℕ) := [(3632,598),(3668,604),(3710,610),(3766,617),(3816,626)]
theorem s87_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_3 := ClosedCusp.Dyadic236.Wheel.B87S3.paid

def s87_4 := job87.block.steps[4]'(by decide +kernel)
def caps87_4 : List (ℕ×ℕ) := [(3542,585),(3576,591),(3620,596),(3668,604),(3716,612),(3736,613)]
theorem s87_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job87 s87_4 := ClosedCusp.Dyadic236.Wheel.B87S4.paid

theorem paid87 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job87.block.steps, PrimeHeightJob r job87 s := by
  intro s hs
  change s∈[s87_0,s87_1,s87_2,s87_3,s87_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s87_0_paid pe
  · exact s87_1_paid pe
  · exact s87_2_paid pe
  · exact s87_3_paid pe
  · exact s87_4_paid pe
#print axioms paid87
def s88_0 := job88.block.steps[0]'(by decide +kernel)
def caps88_0 : List (ℕ×ℕ) := [(3542,585),(3576,591),(3620,596),(3630,597)]
theorem s88_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_0 := ClosedCusp.Dyadic236.Wheel.B88S0.paid

def s88_1 := job88.block.steps[1]'(by decide +kernel)
def caps88_1 : List (ℕ×ℕ) := [(3348,558),(3372,561),(3398,565),(3438,570),(3504,577),(3558,588),(3630,597)]
theorem s88_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_1 := ClosedCusp.Dyadic236.Wheel.B88S1.paid

def s88_2 := job88.block.steps[2]'(by decide +kernel)
theorem s88_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_2 := by
  have src := CommonWheel236All.paid (88,2) (by decide +kernel) ActualS8Row236.job88 (ActualS8Row236.job88.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s88_3 := job88.block.steps[3]'(by decide +kernel)
def caps88_3 : List (ℕ×ℕ) := [(3131,520),(3158,528),(3182,532),(3212,536),(3260,542),(3276,544)]
theorem s88_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_3 := ClosedCusp.Dyadic236.Wheel.B88S3.paid

def s88_4 := job88.block.steps[4]'(by decide +kernel)
def caps88_4 : List (ℕ×ℕ) := [(3054,508),(3108,516),(3150,524),(3182,532),(3186,533)]
theorem s88_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_4 := ClosedCusp.Dyadic236.Wheel.B88S4.paid

def s88_5 := job88.block.steps[5]'(by decide +kernel)
theorem s88_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job88 s88_5 := by
  have src := CommonWheel236All.paid (88,5) (by decide +kernel) ActualS8Row236.job88 (ActualS8Row236.job88.block.steps[5]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s89_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_0 := by
  have src := CommonWheel236All.paid (89,0) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s89_1 := job89.block.steps[1]'(by decide +kernel)
theorem s89_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_1 := by
  have src := CommonWheel236All.paid (89,1) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[1]'(by decide +kernel)) rfl rfl
  exact src
def s89_2 := job89.block.steps[2]'(by decide +kernel)
theorem s89_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_2 := by
  have src := CommonWheel236All.paid (89,2) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[2]'(by decide +kernel)) rfl rfl
  exact src
def s89_3 := job89.block.steps[3]'(by decide +kernel)
theorem s89_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_3 := by
  have src := CommonWheel236All.paid (89,3) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s89_4 := job89.block.steps[4]'(by decide +kernel)
theorem s89_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_4 := by
  have src := CommonWheel236All.paid (89,4) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[4]'(by decide +kernel)) rfl rfl
  exact src
def s89_5 := job89.block.steps[5]'(by decide +kernel)
theorem s89_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_5 := ClosedCusp.Dyadic236.Wheel.B89S5.paid

def s89_6 := job89.block.steps[6]'(by decide +kernel)
theorem s89_6_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_6 := ClosedCusp.Dyadic236.Wheel.B89S6.paid

def s89_7 := job89.block.steps[7]'(by decide +kernel)
theorem s89_7_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_7 := by
  have src := CommonWheel236All.paid (89,7) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[7]'(by decide +kernel)) rfl rfl
  exact src
def s89_8 := job89.block.steps[8]'(by decide +kernel)
theorem s89_8_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job89 s89_8 := by
  have src := CommonWheel236All.paid (89,8) (by decide +kernel) ActualS8Row236.job89 (ActualS8Row236.job89.block.steps[8]'(by decide +kernel)) rfl rfl
  exact src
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
theorem s90_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_0 := by
  have src := CommonWheel236All.paid (90,0) (by decide +kernel) ActualS8Row236.job90 (ActualS8Row236.job90.block.steps[0]'(by decide +kernel)) rfl rfl
  exact src
def s90_1 := job90.block.steps[1]'(by decide +kernel)
def caps90_1 : List (ℕ×ℕ) := [(2010,350),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2060,357),(2064,358),(2076,360),(2079,361),(2102,363),(2116,364),(2120,365),(2132,367),(2148,369),(2154,370),(2168,372)]
theorem s90_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_1 := by
  have sub : caps90_1 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps90_1.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 237 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job90 s90_1 rfl (by decide +kernel) (by decide +kernel)
def s90_2 := job90.block.steps[2]'(by decide +kernel)
def caps90_2 : List (ℕ×ℕ) := [(1958,340),(1966,342),(1982,344),(1992,346),(2000,348),(2004,349),(2010,350),(2016,351),(2020,352),(2024,353),(2034,354),(2036,355),(2050,356),(2060,357)]
theorem s90_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_2 := by
  have sub : caps90_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps90_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 237 rfl .leaf job90 s90_2 rfl (by decide +kernel) (by decide +kernel)
def s90_3 := job90.block.steps[3]'(by decide +kernel)
def caps90_3 : List (ℕ×ℕ) := [(1902,333),(1922,334),(1932,335),(1936,336),(1940,337),(1944,338),(1951,339),(1962,341),(1966,342),(1970,343),(1982,344),(1988,345),(1992,346),(2000,348),(2004,349),(2010,350)]
theorem s90_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_3 := by
  have sub : caps90_3 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps90_3.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 237 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job90 s90_3 rfl (by decide +kernel) (by decide +kernel)
def s90_4 := job90.block.steps[4]'(by decide +kernel)
def caps90_4 : List (ℕ×ℕ) := [(1832,322),(1876,327),(1932,335),(1957,340)]
theorem s90_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_4 := ClosedCusp.Dyadic236.Wheel.B90S4.paid

def s90_5 := job90.block.steps[5]'(by decide +kernel)
def caps90_5 : List (ℕ×ℕ) := [(1830,321),(1866,325)]
theorem s90_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job90 s90_5 := ClosedCusp.Dyadic236.Wheel.B90S5.paid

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
end
end ClosedCusp.Dyadic236.Exec
