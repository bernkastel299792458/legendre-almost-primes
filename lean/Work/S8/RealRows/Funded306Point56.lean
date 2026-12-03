import S8.RealRows.Funded306
import RowWheel
import CapsGroup127
namespace ClosedCusp.Funded306.Point56
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s165_0 := job165.block.steps[0]'(by decide +kernel)
def caps165_0 : List (ℕ×ℕ) := [(21,7)]
theorem s165_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job165 s165_0 := by
  have sub : caps165_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps165_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job165 s165_0 rfl (by decide +kernel) (by decide +kernel)
def s165_1 := job165.block.steps[1]'(by decide +kernel)
def caps165_1 : List (ℕ×ℕ) := [(21,7)]
theorem s165_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job165 s165_1 := by
  have sub : caps165_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps165_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job165 s165_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid165 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job165.block.steps, PrimeHeightJob r job165 s := by
  intro s hs
  change s∈[s165_0,s165_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s165_0_paid pe
  · exact s165_1_paid pe
#print axioms paid165
def s166_0 := job166.block.steps[0]'(by decide +kernel)
def caps166_0 : List (ℕ×ℕ) := [(21,7)]
theorem s166_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job166 s166_0 := by
  have sub : caps166_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps166_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 325 rfl .leaf job166 s166_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid166 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job166.block.steps, PrimeHeightJob r job166 s := by
  intro s hs
  change s∈[s166_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s166_0_paid pe
#print axioms paid166
end
end ClosedCusp.Funded306.Point56
