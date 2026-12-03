import S8.RealRows.Dyadic250Plan
import S8.RealRows.Funded250
import RowWheel
import S8.RealRows.CommonWheel250All
import Caps67u4
import Caps73u4
import Caps73u1
import CapsGroup97
import Caps67u1
import CapsGroup127
import S8.RealRows.Dyadic250Wheel200
namespace ClosedCusp.Dyadic250.Exec
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s126_0 := job126.block.steps[0]'(by decide +kernel)
theorem s126_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_0 := ClosedCusp.Dyadic250.Wheel.B126S0.paid

def s126_1 := job126.block.steps[1]'(by decide +kernel)
theorem s126_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_1 := ClosedCusp.Dyadic250.Wheel.B126S1.paid

def s126_2 := job126.block.steps[2]'(by decide +kernel)
theorem s126_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_2 := ClosedCusp.Dyadic250.Wheel.B126S2.paid

def s126_3 := job126.block.steps[3]'(by decide +kernel)
theorem s126_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_3 := ClosedCusp.Dyadic250.Wheel.B126S3.paid

def s126_4 := job126.block.steps[4]'(by decide +kernel)
theorem s126_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job126 s126_4 := ClosedCusp.Dyadic250.Wheel.B126S4.paid

theorem paid126 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job126.block.steps, PrimeHeightJob r job126 s := by
  intro s hs
  change s∈[s126_0,s126_1,s126_2,s126_3,s126_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s126_0_paid pe
  · exact s126_1_paid pe
  · exact s126_2_paid pe
  · exact s126_3_paid pe
  · exact s126_4_paid pe
#print axioms paid126
def s127_0 := job127.block.steps[0]'(by decide +kernel)
theorem s127_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_0 := ClosedCusp.Dyadic250.Wheel.B127S0.paid

def s127_1 := job127.block.steps[1]'(by decide +kernel)
theorem s127_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_1 := ClosedCusp.Dyadic250.Wheel.B127S1.paid

def s127_2 := job127.block.steps[2]'(by decide +kernel)
theorem s127_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_2 := ClosedCusp.Dyadic250.Wheel.B127S2.paid

def s127_3 := job127.block.steps[3]'(by decide +kernel)
theorem s127_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_3 := by
  have src := CommonWheel250All.paid (127,3) (by decide +kernel) ActualS8Row250.job127 (ActualS8Row250.job127.block.steps[3]'(by decide +kernel)) rfl rfl
  exact src
def s127_4 := job127.block.steps[4]'(by decide +kernel)
def caps127_4 : List (ℕ×ℕ) := [(1957,340),(1992,346),(2000,348),(2020,352),(2050,356),(2060,357),(2086,361),(2102,363),(2126,366),(2168,372),(2202,379),(2232,382)]
theorem s127_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job127 s127_4 := by
  have sub : caps127_4 ⊆ Caps73u1.bounds := List.Sublist.subset ((by decide +kernel) : caps127_4.Sublist Caps73u1.bounds)
  exact RowWheel.cap_paid (domain:=p73.wheel) (fun c hc=>Caps73u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job127 s127_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid127 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job127.block.steps, PrimeHeightJob r job127 s := by
  intro s hs
  change s∈[s127_0,s127_1,s127_2,s127_3,s127_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s127_0_paid pe
  · exact s127_1_paid pe
  · exact s127_2_paid pe
  · exact s127_3_paid pe
  · exact s127_4_paid pe
#print axioms paid127
def s128_0 := job128.block.steps[0]'(by decide +kernel)
def caps128_0 : List (ℕ×ℕ) := [(1896,331),(1919,334),(1947,339),(1962,341),(1982,344),(1984,345),(2004,349),(2020,352),(2024,353),(2034,354),(2036,355),(2060,357),(2064,358),(2079,361),(2102,363),(2132,367),(2160,371)]
theorem s128_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_0 := by
  have sub : caps128_0 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps128_0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job128 s128_0 rfl (by decide +kernel) (by decide +kernel)
def s128_1 := job128.block.steps[1]'(by decide +kernel)
def caps128_1 : List (ℕ×ℕ) := [(1850,323),(1872,326),(1892,330),(1922,334),(1956,339),(1966,342),(1982,344),(1988,345),(1991,346),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356),(2072,359),(2102,363),(2116,364)]
theorem s128_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_1 := by
  have sub : caps128_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps128_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job128 s128_1 rfl (by decide +kernel) (by decide +kernel)
def s128_2 := job128.block.steps[2]'(by decide +kernel)
def caps128_2 : List (ℕ×ℕ) := [(1806,315),(1828,320),(1850,323),(1854,324),(1872,326),(1882,328),(1884,329),(1892,330),(1896,331),(1902,333),(1919,334),(1940,337),(1947,339),(1962,341),(1970,343),(1984,345),(1994,347),(2004,349),(2016,351),(2024,353),(2034,354),(2050,356)]
theorem s128_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_2 := by
  have sub : caps128_2 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps128_2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job128 s128_2 rfl (by decide +kernel) (by decide +kernel)
def s128_3 := job128.block.steps[3]'(by decide +kernel)
def caps128_3 : List (ℕ×ℕ) := [(1722,300),(1742,304),(1750,305),(1770,309),(1772,310),(1784,313),(1802,314),(1806,315),(1824,319),(1828,320),(1832,322),(1850,323),(1855,325),(1872,326),(1876,327),(1890,329),(1892,330),(1896,331),(1902,333),(1919,334),(1940,337),(1958,340),(1962,341),(1966,342),(1982,344),(1994,347),(2004,349)]
theorem s128_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_3 := by
  have sub : caps128_3 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps128_3.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) job128 s128_3 rfl (by decide +kernel) (by decide +kernel)
def s128_4 := job128.block.steps[4]'(by decide +kernel)
def caps128_4 : List (ℕ×ℕ) := [(1622,286),(1636,288),(1662,291),(1692,296),(1722,300),(1726,301),(1742,304),(1760,307),(1776,311),(1784,313),(1797,314),(1806,315),(1824,319),(1832,322),(1850,323),(1872,326),(1890,329)]
theorem s128_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job128 s128_4 := by
  have sub : caps128_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps128_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job128 s128_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid128 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job128.block.steps, PrimeHeightJob r job128 s := by
  intro s hs
  change s∈[s128_0,s128_1,s128_2,s128_3,s128_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s128_0_paid pe
  · exact s128_1_paid pe
  · exact s128_2_paid pe
  · exact s128_3_paid pe
  · exact s128_4_paid pe
#print axioms paid128
def s129_0 := job129.block.steps[0]'(by decide +kernel)
def caps129_0 : List (ℕ×ℕ) := [(1610,285),(1630,287),(1662,291),(1672,292),(1696,297),(1706,299),(1730,302),(1756,306),(1772,310),(1784,313),(1802,314)]
theorem s129_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_0 := by
  have sub : caps129_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps129_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job129 s129_0 rfl (by decide +kernel) (by decide +kernel)
def s129_1 := job129.block.steps[1]'(by decide +kernel)
def caps129_1 : List (ℕ×ℕ) := [(1566,277),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1607,285),(1622,286),(1650,289),(1662,291),(1682,294),(1696,297),(1722,300),(1742,304),(1764,308),(1782,312),(1793,314)]
theorem s129_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_1 := by
  have sub : caps129_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps129_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job129 s129_1 rfl (by decide +kernel) (by decide +kernel)
def s129_2 := job129.block.steps[2]'(by decide +kernel)
def caps129_2 : List (ℕ×ℕ) := [(1535,267),(1552,275),(1566,277),(1568,278),(1572,279),(1580,280),(1584,281),(1590,282),(1602,283),(1606,284),(1610,285),(1622,286),(1630,287),(1636,288),(1650,289),(1652,290),(1672,292),(1680,293),(1692,296),(1706,299),(1726,301),(1742,304)]
theorem s129_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_2 := by
  have sub : caps129_2 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps129_2.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job129 s129_2 rfl (by decide +kernel) (by decide +kernel)
def s129_3 := job129.block.steps[3]'(by decide +kernel)
def caps129_3 : List (ℕ×ℕ) := [(1482,258),(1535,267),(1546,274),(1562,276),(1572,279),(1584,281),(1602,283),(1622,286),(1652,290),(1688,295),(1692,296)]
theorem s129_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_3 := ClosedCusp.Dyadic250.Wheel.B129S3.paid

def s129_4 := job129.block.steps[4]'(by decide +kernel)
def caps129_4 : List (ℕ×ℕ) := [(1387,243),(1422,248),(1460,255),(1496,261),(1535,267),(1552,275),(1568,278),(1584,281),(1602,283)]
theorem s129_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_4 := ClosedCusp.Dyadic250.Wheel.B129S4.paid

def s129_5 := job129.block.steps[5]'(by decide +kernel)
theorem s129_5_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job129 s129_5 := ClosedCusp.Dyadic250.Wheel.B129S5.paid

theorem paid129 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job129.block.steps, PrimeHeightJob r job129 s := by
  intro s hs
  change s∈[s129_0,s129_1,s129_2,s129_3,s129_4,s129_5] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s129_0_paid pe
  · exact s129_1_paid pe
  · exact s129_2_paid pe
  · exact s129_3_paid pe
  · exact s129_4_paid pe
  · exact s129_5_paid pe
#print axioms paid129
end
end ClosedCusp.Dyadic250.Exec
