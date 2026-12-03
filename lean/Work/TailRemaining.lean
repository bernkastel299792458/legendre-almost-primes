import TailWheel565
import TailWheel625
import RayTerminalPaid
namespace K1Tail
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28
set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section

def finiteRow (i : Fin 2) : BandRow := if i=0 then r565 else r625
def finitePlan (i : Fin 2) : OuterPlan := if i=0 then plan565 else plan625
def finitePaid (i : Fin 2) : List (ℕ×ℕ) := if i=0 then prices565 else prices625
theorem finite_checks (i : Fin 2) : (finitePlan i).check (finiteRow i)=true := by
  fin_cases i
  · exact checked565
  · exact checked625
theorem finite_prices (i : Fin 2) (j k : ℕ) (h : (j,k)∈finitePaid i) :
    ∃ b e, (finitePlan i).jobs[j]?=some b ∧ b.block.steps[k]?=some e ∧ PrimeHeightJob (finiteRow i) b e := by
  fin_cases i
  · exact cell565 j k h
  · exact cell625 j k h

def farSlots : List ℕ := [114,115,116]
theorem far_cells {j : ℕ} {b : BlockJob} (hj : j∈farSlots) (hb : Ray.terminalPlan.jobs[j]?=some b)
    (s : AbelStep) (hs : s∈b.block.steps) : PrimeHeightJob Ray.far b s := by
  simp only [farSlots,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl
  · have eq : rayJob 0=b := Option.some.inj (by exact hb)
    subst b; exact Ray.far_price 0 s hs
  · have eq : rayJob 1=b := Option.some.inj (by exact hb)
    subst b; exact Ray.far_price 1 s hs
  · have eq : rayJob 2=b := Option.some.inj (by exact hb)
    subst b; exact Ray.far_price 2 s hs

structure TailRemaining : Prop where
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j k : ℕ) (b : BlockJob) (s : AbelStep),
    (finitePlan i).jobs[j]?=some b → b.block.steps[k]?=some s → (j,k)∉finitePaid i → PrimeHeightJob (finiteRow i) b s
  finiteOsc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (b : BlockJob), b∈(finitePlan i).jobs →
    b.model ≠ .pointwise → OscillationJob (finiteRow i) b
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j≠117 → OnRow Ray.r (fun n =>
      (j∈farSlots → logX n < 4000) → b.model.paysStep Ray.r n s)
  rayOsc : LegendreInputs.PrimeEstimates → ∀ b∈Ray.terminalPlan.jobs, b.model ≠ .pointwise →
    OscillationJob Ray.r b

theorem finite_registration (rem : TailRemaining) (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) :
    NegativeRegistration (finiteRow i) (finitePlan i) := by
  refine ⟨finite_checks i,?_,rem.finiteOsc pe i⟩
  intro b hb s hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  by_cases h : (j,k)∈finitePaid i
  · obtain ⟨b',s',hb',hs',p⟩ := finite_prices i j k h
    have eb : b'=b := Option.some.inj (hb'.symm.trans hj)
    subst b
    exact (Option.some.inj (hs'.symm.trans hk) : s'=s) ▸ p
  · exact rem.finitePrice pe i j k b s hj hk h

theorem ray_registration (rem : TailRemaining) (pe : LegendreInputs.PrimeEstimates) :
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

theorem registered (rem : TailRemaining) (pe : LegendreInputs.PrimeEstimates) :
    ∀ t∈k1S5Rows, ∃ p : OuterPlan, NegativeRegistration t p := by
  intro t ht
  simp only [k1S5Rows,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨finitePlan 0,finite_registration rem pe 0⟩
  · exact ⟨finitePlan 1,finite_registration rem pe 1⟩
  · exact ⟨Ray.terminalPlan,ray_registration rem pe⟩
#print axioms registered
end
end K1Tail
