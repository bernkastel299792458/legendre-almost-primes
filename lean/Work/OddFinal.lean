import Odd565Paid
import Odd625Paid
import OddRayPaid

namespace K1Next.OddFinal
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000

def finiteCut (i : Fin 2) : ℕ := if i=0 then 168 else 165
def frozen (i : Fin 2) : OuterPlan := if i=0 then plan565 else plan625
def finite (i : Fin 2) : OuterPlan := if i=0 then Odd565.plan else Odd625.plan

theorem align {i : Fin 2} {j : ℕ} (h : j<finiteCut i) :
    (finite i).jobs[j]?=(frozen i).jobs[j]? := by
  fin_cases i
  · exact Odd565.previous j h
  · exact Odd625.previous j h

theorem paid {i : Fin 2} {j : ℕ} {b : BlockJob} (hi : finiteCut i ≤ j)
    (hj : (finite i).jobs[j]?=some b) :
    (∀ s∈b.block.steps, PrimeHeightJob (finiteRow i) b s) ∧ OscillationJob (finiteRow i) b := by
  fin_cases i
  · exact Odd565.suffix hi hj
  · exact Odd625.suffix hi hj

structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (frozen i).jobs[j]?=some b → s∈b.block.steps → j<finiteCut i → PrimeHeightJob (finiteRow i) b s
  finiteOsc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob),
    (frozen i).jobs[j]?=some b → j<finiteCut i → b.model ≠ .pointwise → OscillationJob (finiteRow i) b
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<112 → PrimeHeightJob Ray.r b s
  rayOsc : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob),
    Ray.terminalPlan.jobs[j]?=some b → j<112 → b.model ≠ .pointwise → OscillationJob Ray.r b

theorem finite_registration (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) :
    NegativeRegistration (finiteRow i) (finite i) := by
  refine ⟨?_,?_,?_⟩
  · fin_cases i
    · exact Odd565.checked
    · exact Odd625.checked
  · intro b hb s hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    by_cases small : j<finiteCut i
    · exact h.finitePrice pe i j b s ((align small).symm.trans hj) hs small
    · exact (paid (by omega) hj).1 s hs
  · intro b hb model
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    by_cases small : j<finiteCut i
    · exact h.finiteOsc pe i j b ((align small).symm.trans hj) small model
    · exact (paid (by omega) hj).2

theorem ray_registration (h : Remaining) (pe : LegendreInputs.PrimeEstimates) :
    NegativeRegistration Ray.r OddRay.plan := by
  refine ⟨OddRay.checked,?_,?_⟩
  · intro b hb s hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    by_cases head : j<112
    · exact h.rayPrice pe j b s ((OddRay.previous j head).symm.trans hj) hs head
    · exact (OddRay.suffix (by omega) hj).1 s hs
  · intro b hb model
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
    by_cases head : j<112
    · exact h.rayOsc pe j b ((OddRay.previous j head).symm.trans hj) head model
    · exact (OddRay.suffix (by omega) hj).2

theorem remaining_to_final (h : Remaining) : LegendreP2.Final.Pending := by
  refine K1Assembly.multi_to_pending ⟨h.price,h.osc,?_⟩
  intro pe t ht
  simp only [k1S5Rows,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨finite 0,finite_registration h pe 0⟩
  · exact ⟨finite 1,finite_registration h pe 1⟩
  · exact ⟨OddRay.plan,ray_registration h pe⟩

#print axioms paid
#print axioms remaining_to_final
end
end K1Next.OddFinal
