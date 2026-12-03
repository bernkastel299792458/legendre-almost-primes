import Fees565_0
import Fees565_8
import Fees565_16
import Fees565_24
import Fees565_32
import Fees565_40
import Fees565_48
import Fees565_56
import Fees565_64
import Extra565_0
import Extra565_8
import Fees625_0
import Fees625_8
import Fees625_16
import Fees625_24
import Fees625_32
import Extra625_0
import Fees950_0
import WideFunds
namespace K1Next.Wide.FullSquares
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
noncomputable section
set_option maxRecDepth 400000
set_option maxHeartbeats 0
def cover565 (b : BlockJob) (s : AbelStep) : Prop :=
(∃ c ∈ Fees565_0.entries, Fees565_0.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_8.entries, Fees565_8.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_16.entries, Fees565_16.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_24.entries, Fees565_24.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_32.entries, Fees565_32.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_40.entries, Fees565_40.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_48.entries, Fees565_48.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_56.entries, Fees565_56.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees565_64.entries, Fees565_64.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Extra565_0.entries, Extra565_0.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Extra565_8.entries, Extra565_8.job c.idx=b ∧ s∈partSteps b c.pick)
theorem paid565 {b : BlockJob} {s : AbelStep} (h : cover565 b s) : PrimeHeightJob r565 b s := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_0.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_8.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_16.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_24.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_32.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_40.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_48.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_56.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees565_64.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Extra565_0.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Extra565_8.paid c hc s hs
def cover625 (b : BlockJob) (s : AbelStep) : Prop :=
(∃ c ∈ Fees625_0.entries, Fees625_0.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees625_8.entries, Fees625_8.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees625_16.entries, Fees625_16.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees625_24.entries, Fees625_24.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Fees625_32.entries, Fees625_32.job c.idx=b ∧ s∈partSteps b c.pick) ∨
  (∃ c ∈ Extra625_0.entries, Extra625_0.job c.idx=b ∧ s∈partSteps b c.pick)
theorem paid625 {b : BlockJob} {s : AbelStep} (h : cover625 b s) : PrimeHeightJob r625 b s := by
  rcases h with h | h | h | h | h | h
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees625_0.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees625_8.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees625_16.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees625_24.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Fees625_32.paid c hc s hs
  · obtain ⟨c,hc,rfl,hs⟩ := h
    exact Extra625_0.paid c hc s hs
def cover950 (b : BlockJob) (s : AbelStep) : Prop :=
(∃ c ∈ Fees950_0.entries, Fees950_0.job c.idx=b ∧ s∈partSteps b c.pick)
theorem paid950 {b : BlockJob} {s : AbelStep} (h : cover950 b s) : PrimeHeightJob Ray.r b s := by
  obtain ⟨c,hc,rfl,hs⟩ := h
  exact Fees950_0.paid c hc s hs
def finiteCovered (i : Fin 2) (b : BlockJob) (s : AbelStep) : Prop := if i=0 then cover565 b s else cover625 b s
theorem finitePaid (i : Fin 2) {b : BlockJob} {s : AbelStep} (h : finiteCovered i b s) : PrimeHeightJob (finiteRow i) b s := by
  fin_cases i
  · exact paid565 h
  · exact paid625 h
structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<K1Next.OddFinal.finiteCut i → ¬ finiteCovered i b s → PrimeHeightJob (finiteRow i) b s
  finiteOsc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → j<K1Next.OddFinal.finiteCut i → b.model ≠ .pointwise → OscillationJob (finiteRow i) b
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<112 → ¬ cover950 b s → PrimeHeightJob Ray.r b s
  rayOsc : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob),
    Ray.terminalPlan.jobs[j]?=some b → j<112 → b.model ≠ .pointwise → OscillationJob Ray.r b

theorem assemble (h : Remaining) : K1Next.OddFinal.Remaining := by
  refine ⟨h.price,h.osc,?_,h.finiteOsc,?_,h.rayOsc⟩
  · intro pe i j b s hj hs head
    by_cases paid : finiteCovered i b s
    · exact finitePaid i paid
    · exact h.finitePrice pe i j b s hj hs head paid
  · intro pe j b s hj hs head
    by_cases paid : cover950 b s
    · exact paid950 paid
    · exact h.rayPrice pe j b s hj hs head paid

theorem remaining_to_final (h : Remaining) : LegendreP2.Final.Pending :=
  K1Next.OddFinal.remaining_to_final (assemble h)
#print axioms remaining_to_final
end
end K1Next.Wide.FullSquares
