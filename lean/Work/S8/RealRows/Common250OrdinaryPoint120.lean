import S8.RealRows.Funded250
import RowWheel
import Caps67u1
import CapsGroup97
namespace ClosedCusp.Funded250.CheckedPoint120
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s158_0 := job158.block.steps[0]'(by decide +kernel)
def caps158_0 : List (ℕ×ℕ) := [(10,4)]
theorem s158_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_0 := by
  have sub : caps158_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job158 s158_0 rfl (by decide +kernel) (by decide +kernel)
def s158_1 := job158.block.steps[1]'(by decide +kernel)
def caps158_1 : List (ℕ×ℕ) := [(10,4)]
theorem s158_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_1 := by
  have sub : caps158_1 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_1.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job158 s158_1 rfl (by decide +kernel) (by decide +kernel)
def s158_2 := job158.block.steps[2]'(by decide +kernel)
def caps158_2 : List (ℕ×ℕ) := [(10,4)]
theorem s158_2_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_2 := by
  have sub : caps158_2 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_2.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl .leaf job158 s158_2 rfl (by decide +kernel) (by decide +kernel)
def s158_3 := job158.block.steps[3]'(by decide +kernel)
def caps158_3 : List (ℕ×ℕ) := [(9,4)]
theorem s158_3_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_3 := by
  have sub : caps158_3 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_3.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab .leaf .leaf) job158 s158_3 rfl (by decide +kernel) (by decide +kernel)
def s158_4 := job158.block.steps[4]'(by decide +kernel)
def caps158_4 : List (ℕ×ℕ) := [(9,4)]
theorem s158_4_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job158 s158_4 := by
  have sub : caps158_4 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps158_4.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 254 rfl .leaf job158 s158_4 rfl (by decide +kernel) (by decide +kernel)
theorem paid158 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job158.block.steps, PrimeHeightJob r job158 s := by
  intro s hs
  change s∈[s158_0,s158_1,s158_2,s158_3,s158_4] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s158_0_paid pe
  · exact s158_1_paid pe
  · exact s158_2_paid pe
  · exact s158_3_paid pe
  · exact s158_4_paid pe
#print axioms paid158
def s159_0 := job159.block.steps[0]'(by decide +kernel)
def caps159_0 : List (ℕ×ℕ) := [(9,4)]
theorem s159_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_0 := by
  have sub : caps159_0 ⊆ Caps97u1.bounds := List.Sublist.subset ((by decide +kernel) : caps159_0.Sublist Caps97u1.bounds)
  exact RowWheel.cap_paid (domain:=p97.wheel) (fun c hc=>Caps97u1.sound c (sub hc))
    r context.adm context.deg 254 rfl (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) job159 s159_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job159.block.steps, PrimeHeightJob r job159 s := by
  intro s hs
  change s∈[s159_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s159_0_paid pe
#print axioms paid159
end
end ClosedCusp.Funded250.CheckedPoint120
