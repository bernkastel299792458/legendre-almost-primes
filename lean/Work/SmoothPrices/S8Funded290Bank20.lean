import Caps67u1
import CapsGroup109
import CapsGroup127
import RowWheel
import S8.RealRows.Sparse290J159K0
import S8.RealRows.Sparse290J160K1
import S8.RealRows.Sparse290Plan
import SmoothPrices.S8Wheel290
namespace ClosedCusp.Sparse290.CondensedPoint64
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
open H25 H25.WheelDomain H25.WheelTables
def s159_0 := job159.block.steps[0]'(by decide +kernel)
theorem s159_0_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job159 s159_0 := J159K0.paid
theorem paid159 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job159.block.steps, PrimeHeightJob r job159 s := by
  intro s hs
  change s∈[s159_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s159_0_paid pe
#print axioms paid159
def s160_0 := job160.block.steps[0]'(by decide +kernel)
def caps160_0 : List (ℕ×ℕ) := [(90,21)]
theorem s160_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job160 s160_0 := by
  have sub : caps160_0 ⊆ Caps67u1.bounds := List.Sublist.subset ((by decide +kernel) : caps160_0.Sublist Caps67u1.bounds)
  exact RowWheel.cap_paid (domain:=p67.wheel) (fun c hc=>Caps67u1.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab .leaf .leaf) job160 s160_0 rfl (by decide +kernel) (by decide +kernel)
def s160_1 := job160.block.steps[1]'(by decide +kernel)
theorem s160_1_paid (_pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job160 s160_1 := J160K1.paid
theorem paid160 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job160.block.steps, PrimeHeightJob r job160 s := by
  intro s hs
  change s∈[s160_0,s160_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s160_0_paid pe
  · exact s160_1_paid pe
#print axioms paid160
def s161_0 := job161.block.steps[0]'(by decide +kernel)
def caps161_0 : List (ℕ×ℕ) := [(21,7)]
theorem s161_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job161 s161_0 := by
  have sub : caps161_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps161_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 306 rfl .leaf job161 s161_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid161 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job161.block.steps, PrimeHeightJob r job161 s := by
  intro s hs
  change s∈[s161_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s161_0_paid pe
#print axioms paid161
def s162_0 := job162.block.steps[0]'(by decide +kernel)
def caps162_0 : List (ℕ×ℕ) := [(21,7)]
theorem s162_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job162 s162_0 := by
  have sub : caps162_0 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps162_0.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 306 rfl .leaf job162 s162_0 rfl (by decide +kernel) (by decide +kernel)
def s162_1 := job162.block.steps[1]'(by decide +kernel)
def caps162_1 : List (ℕ×ℕ) := [(21,7)]
theorem s162_1_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job162 s162_1 := by
  have sub : caps162_1 ⊆ Caps127u1.bounds := List.Sublist.subset ((by decide +kernel) : caps162_1.Sublist Caps127u1.bounds)
  exact RowWheel.cap_paid (domain:=p127.wheel) (fun c hc=>Caps127u1.sound c (sub hc))
    r context.adm context.deg 306 rfl .leaf job162 s162_1 rfl (by decide +kernel) (by decide +kernel)
theorem paid162 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job162.block.steps, PrimeHeightJob r job162 s := by
  intro s hs
  change s∈[s162_0,s162_1] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact s162_0_paid pe
  · exact s162_1_paid pe
#print axioms paid162
def s163_0 := job163.block.steps[0]'(by decide +kernel)
def caps163_0 : List (ℕ×ℕ) := [(12,4),(13,5)]
theorem s163_0_paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob r job163 s163_0 := by
  have sub : caps163_0 ⊆ Caps109u1.bounds := List.Sublist.subset ((by decide +kernel) : caps163_0.Sublist Caps109u1.bounds)
  exact RowWheel.cap_paid (domain:=p109.wheel) (fun c hc=>Caps109u1.sound c (sub hc))
    r context.adm context.deg 306 rfl (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) job163 s163_0 rfl (by decide +kernel) (by decide +kernel)
theorem paid163 (pe : LegendreInputs.PrimeEstimates) : ∀ s∈job163.block.steps, PrimeHeightJob r job163 s := by
  intro s hs
  change s∈[s163_0] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact s163_0_paid pe
#print axioms paid163
end
end ClosedCusp.Sparse290.CondensedPoint64

namespace ClosedCusp.Sparse290.Condensed
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final Q4 Q7 G28 K1Next.SmoothPrices
noncomputable section
set_option maxRecDepth 380000
set_option maxHeartbeats 0
set_option Elab.async false
def Point64Bank : Ledger.Prices r plan := by
  refine ⟨[159, 160, 161, 162, 163],?_⟩
  intro pe j listed b atJob
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | listed
  · have e : job159=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint64.paid159 pe
  rcases listed with rfl | listed
  · have e : job160=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint64.paid160 pe
  rcases listed with rfl | listed
  · have e : job161=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint64.paid161 pe
  rcases listed with rfl | listed
  · have e : job162=b := Option.some.inj atJob
    exact e ▸ ClosedCusp.Sparse290.CondensedPoint64.paid162 pe
  subst j
  have e : job163=b := Option.some.inj atJob
  exact e ▸ ClosedCusp.Sparse290.CondensedPoint64.paid163 pe
end
end ClosedCusp.Sparse290.Condensed

