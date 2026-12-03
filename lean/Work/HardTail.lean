import TailRemaining
import TailAbs565Paid
import TailLight625Paid

namespace K1Tail.Hard
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
set_option maxHeartbeats 0
set_option maxRecDepth 400000
noncomputable section

def plan (i : Fin 2) : OuterPlan := if i=0 then AllAbs565.plan else Light625.plan
def paid (i : Fin 2) (j k : ℕ) : Prop := if i=0 then j∈AllAbs565.slots else (j,k)∈Light625.prices
theorem checked (i : Fin 2) : (plan i).check (finiteRow i)=true := by
  fin_cases i
  · exact AllAbs565.checked
  · exact Light625.checked

theorem finite_price {i : Fin 2} {j k : ℕ} {b : BlockJob} {s : AbelStep}
    (h : paid i j k) (hb : (plan i).jobs[j]?=some b) (hs : b.block.steps[k]?=some s) :
    PrimeHeightJob (finiteRow i) b s := by
  fin_cases i
  · obtain ⟨b',hb',hp,_⟩ := AllAbs565.paid j h
    have eq : b'=b := Option.some.inj (hb'.symm.trans hb)
    subst b
    exact hp s (List.mem_iff_getElem?.mpr ⟨k,hs⟩)
  · obtain ⟨b',s',hb',hs',hp⟩ := Light625.cells j k h
    have eq : b'=b := Option.some.inj (hb'.symm.trans hb)
    subst b
    exact (Option.some.inj (hs'.symm.trans hs) : s'=s) ▸ hp

structure Remaining : Prop where
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j k : ℕ) (b : BlockJob) (s : AbelStep),
    (plan i).jobs[j]?=some b → b.block.steps[k]?=some s → ¬paid i j k → PrimeHeightJob (finiteRow i) b s
  finiteOsc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (b : BlockJob), b∈(plan i).jobs →
    b.model ≠ .pointwise → OscillationJob (finiteRow i) b
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j≠117 → OnRow Ray.r (fun n =>
      (j∈farSlots → logX n < 4000) → b.model.paysStep Ray.r n s)
  rayOsc : LegendreInputs.PrimeEstimates → ∀ b∈Ray.terminalPlan.jobs, b.model ≠ .pointwise →
    OscillationJob Ray.r b

theorem finite_registration (rem : Remaining) (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) :
    NegativeRegistration (finiteRow i) (plan i) := by
  refine ⟨checked i,?_,rem.finiteOsc pe i⟩
  intro b hb s hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  by_cases h : paid i j k
  · exact finite_price h hj hk
  · exact rem.finitePrice pe i j k b s hj hk h

theorem ray_registration (rem : Remaining) (pe : LegendreInputs.PrimeEstimates) :
    NegativeRegistration Ray.r Ray.terminalPlan := by
  refine ⟨Ray.terminal_check,?_,rem.rayOsc pe⟩
  intro b hb s hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  by_cases last : j=117
  · subst j
    have eq : Ray.terminalJob=b := Option.some.inj (by exact hj)
    subst b
    exact Ray.terminal_block.2.1 s hs
  · intro n hn hc
    by_cases h : j∈farSlots ∧ 4000 ≤ logX n
    · have p := far_cells h.1 hj s hs n hn ⟨h.2,hc.2⟩
      exact p
    · exact rem.rayPrice pe j b s hj hs last n hn hc (fun hj' => lt_of_not_ge (fun h4000 => h ⟨hj',h4000⟩))

theorem registered (rem : Remaining) (pe : LegendreInputs.PrimeEstimates) :
    ∀ t∈k1S5Rows, ∃ p : OuterPlan, NegativeRegistration t p := by
  intro t ht
  simp only [k1S5Rows,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨plan 0,finite_registration rem pe 0⟩
  · exact ⟨plan 1,finite_registration rem pe 1⟩
  · exact ⟨Ray.terminalPlan,ray_registration rem pe⟩
#print axioms registered
end
end K1Tail.Hard
