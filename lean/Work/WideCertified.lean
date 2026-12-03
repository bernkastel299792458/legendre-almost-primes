import WideCompleteDC
import ResFee565_0
import ResFee565_6
import ResFee625_0
import ResFee625_6
import ResFee625_12
import ResFee950_0
namespace K1Next.Wide.Certified
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def covered565 (b : BlockJob) (s : AbelStep) : Prop :=
  (∃ v∈ResFee565_0.entries, ResFee565_0.job v.idx=b ∧ s∈partSteps b v.pick) ∨
  (∃ v∈ResFee565_6.entries, ResFee565_6.job v.idx=b ∧ s∈partSteps b v.pick)
theorem pay565 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} {s : AbelStep} (h : covered565 b s) : PrimeHeightJob r565 b s := by
  rcases h with h | h
  · obtain ⟨v,hv,rfl,hs⟩ := h
    exact ResFee565_0.paid pe v hv s hs
  · obtain ⟨v,hv,rfl,hs⟩ := h
    exact ResFee565_6.paid pe v hv s hs
def covered625 (b : BlockJob) (s : AbelStep) : Prop :=
  (∃ v∈ResFee625_0.entries, ResFee625_0.job v.idx=b ∧ s∈partSteps b v.pick) ∨
  (∃ v∈ResFee625_6.entries, ResFee625_6.job v.idx=b ∧ s∈partSteps b v.pick) ∨
  (∃ v∈ResFee625_12.entries, ResFee625_12.job v.idx=b ∧ s∈partSteps b v.pick)
theorem pay625 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} {s : AbelStep} (h : covered625 b s) : PrimeHeightJob r625 b s := by
  rcases h with h | h | h
  · obtain ⟨v,hv,rfl,hs⟩ := h
    exact ResFee625_0.paid pe v hv s hs
  · obtain ⟨v,hv,rfl,hs⟩ := h
    exact ResFee625_6.paid pe v hv s hs
  · obtain ⟨v,hv,rfl,hs⟩ := h
    exact ResFee625_12.paid pe v hv s hs
def covered950 (b : BlockJob) (s : AbelStep) : Prop :=
  (∃ v∈ResFee950_0.entries, ResFee950_0.job v.idx=b ∧ s∈partSteps b v.pick)
theorem pay950 (pe : LegendreInputs.PrimeEstimates) {b : BlockJob} {s : AbelStep} (h : covered950 b s) : PrimeHeightJob Ray.r b s := by
  obtain ⟨v,hv,rfl,hs⟩ := h
  exact ResFee950_0.paid pe v hv s hs
def fresh (i : Fin 2) (b : BlockJob) (s : AbelStep) := if i=0 then covered565 b s else covered625 b s
theorem finitePay (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) {b : BlockJob} {s : AbelStep} (h : fresh i b s) : PrimeHeightJob (finiteRow i) b s := by
  fin_cases i
  · exact pay565 pe h
  · exact pay625 pe h
structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<K1Next.OddFinal.finiteCut i → ¬ FullSquares.finiteCovered i b s → ¬ fresh i b s → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<112 → ¬ FullSquares.cover950 b s → ¬ covered950 b s → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (b : BlockJob), CompleteDC.listed i b → CompleteDC.nonzero i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ b : BlockJob, CompleteDC.listed950 b → CompleteDC.nonzero950 b

theorem assemble (h : Remaining) : CompleteDC.Remaining := by
  refine ⟨h.price,h.osc,?_,?_,h.finiteNonzero,h.rayNonzero⟩
  · intro pe i j b s hj hs head missing
    by_cases done : fresh i b s
    · exact finitePay pe i done
    · exact h.finitePrice pe i j b s hj hs head missing done
  · intro pe j b s hj hs head missing
    by_cases done : covered950 b s
    · exact pay950 pe done
    · exact h.rayPrice pe j b s hj hs head missing done
theorem remaining_to_final (h : Remaining) : LegendreP2.Final.Pending :=
  CompleteDC.remaining_to_final (assemble h)
#print axioms remaining_to_final
end
end K1Next.Wide.Certified
