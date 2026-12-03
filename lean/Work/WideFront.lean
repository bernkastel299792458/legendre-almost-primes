import ModAll
import PrimeAlternative.RayComplete
import ActualOdd565_0
import ActualOdd565_8
import ActualOdd565_16
import ActualOdd565_24
import ActualOdd625_0
import ActualOdd625_8
import ActualOdd625_16
import ActualOdd950_0
import ActualOdd950_8
namespace K1Next.Wide.Front
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
open Certified OddFees Physical Physical.All
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
def done565 (b : BlockJob) : Prop :=
  (∃ v∈ActualOdd565_0.rows, ActualOdd565_0.job v.idx=b) ∨
  (∃ v∈ActualOdd565_8.rows, ActualOdd565_8.job v.idx=b) ∨
  (∃ v∈ActualOdd565_16.rows, ActualOdd565_16.job v.idx=b) ∨
  (∃ v∈ActualOdd565_24.rows, ActualOdd565_24.job v.idx=b)
theorem pay565 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : done565 b) : ∀ s∈b.block.steps,PrimeHeightJob r565 b s := by
  rcases h with h | h | h | h
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd565_0.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd565_8.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd565_16.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd565_24.paid pe v hv
def done625 (b : BlockJob) : Prop :=
  (∃ v∈ActualOdd625_0.rows, ActualOdd625_0.job v.idx=b) ∨
  (∃ v∈ActualOdd625_8.rows, ActualOdd625_8.job v.idx=b) ∨
  (∃ v∈ActualOdd625_16.rows, ActualOdd625_16.job v.idx=b)
theorem pay625 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : done625 b) : ∀ s∈b.block.steps,PrimeHeightJob r625 b s := by
  rcases h with h | h | h
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd625_0.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd625_8.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd625_16.paid pe v hv
def done950 (b : BlockJob) : Prop :=
  (∃ v∈ActualOdd950_0.rows, ActualOdd950_0.job v.idx=b) ∨
  (∃ v∈ActualOdd950_8.rows, ActualOdd950_8.job v.idx=b)
theorem pay950 (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : done950 b) : ∀ s∈b.block.steps,PrimeHeightJob Ray.r b s := by
  rcases h with h | h
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd950_0.paid pe v hv
  · obtain ⟨v,hv,rfl⟩ := h
    exact ActualOdd950_8.paid pe v hv
def finiteDone (i : Fin 2) (b : BlockJob) := if i=0 then done565 b else done625 b
theorem finitePayment (pe : LegendreInputs.PrimeEstimates) (i : Fin 2) (b : BlockJob) (h : finiteDone i b) : ∀s∈b.block.steps,PrimeHeightJob (finiteRow i) b s := by
  fin_cases i
  · exact pay565 pe b h
  · exact pay625 pe b h
def rayFront (b : BlockJob) : Prop :=
  (∀ v∈DC950_0.rows, DC950_0.job v.idx=b → if v.layout=.ge then (∀ n : ℕ, 1≤n → Ray.r.Contains (logX n) → logX n<3000 → PrimeAlternative.K1Ray.remainingAC v n ≤ Ray.r.unitMass n*(b.block.oscillation-DC950_0.cap v-1/1000000:ℚ)) else Upper v.layout Ray.r b.block v.rad v.rad v.kappa (453/1000) (DC950_0.cap v)) ∧
  (∀ v∈ResDC950_0.rows, ResDC950_0.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_0.cap v)) ∧
  (∀ v∈ResDC950_16.rows, ResDC950_16.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_16.cap v)) ∧
  (∀ v∈ResDC950_32.rows, ResDC950_32.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_32.cap v)) ∧
  (∀ v∈ResDC950_48.rows, ResDC950_48.job v.idx=b → Upper v.layout Ray.r b.block v.rad v.cut v.kappa (453/1000) (ResDC950_48.cap v)) ∧
  (∀ v∈OddDC950_0.rows, OddDC950_0.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_0.cap v)) ∧
  (∀ v∈OddDC950_18.rows, OddDC950_18.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_18.cap v)) ∧
  (∀ v∈OddDC950_36.rows, OddDC950_36.job v.idx=b → OddUpper Ray.r b.block v.lev v.cut v.kappa (470/1000) (OddDC950_36.cap v))
theorem toRay (pe : LegendreInputs.PrimeEstimates) (b : BlockJob) (h : rayFront b) : CompleteDC.nonzero950 b := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_DC950_0 v hv)
    have prev := h.1 v hv rfl
    by_cases ly : v.layout=.ge
    · rw [if_pos ly] at prev
      exact PrimeAlternative.K1Ray.nonzero_of_finite (PrimeAlternative.PrimeBand.expBlockReciprocal_of_pe pe) v hv ly (by simpa only [Rat.cast_sub] using prev)
    · rw [if_neg ly] at prev
      exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.rad v.kappa (453/1000) (DC950_0.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_0 v hv)
    have prev := h.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_0.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_16 v hv)
    have prev := h.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_16.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_32 v hv)
    have prev := h.2.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_32.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_ResDC950_48 v hv)
    have prev := h.2.2.2.2.1 v hv rfl
    exact fromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.rad v.cut v.kappa (453/1000) (ResDC950_48.cap v) v.layout ok squareBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_0 v hv)
    have prev := h.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_0.cap v) ok oddBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_18 v hv)
    have prev := h.2.2.2.2.2.2.1 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_18.cap v) ok oddBudget950 prev
  · intro v hv eq
    subst b
    have ok := of_decide_eq_true (List.all_eq_true.mp shape_OddDC950_36 v hv)
    have prev := h.2.2.2.2.2.2.2 v hv rfl
    exact oddFromUpper pe Ray.r (by decide +kernel) Ray.degree _ v.lev v.cut v.kappa (470/1000) (OddDC950_36.cap v) ok oddBudget950 prev

structure Remaining : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<Flex.headCut i → ¬ FullSquares.finiteCovered i b s → ¬ fresh i b s → ¬ finiteDone i b → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<87 → ¬ FullSquares.cover950 b s → ¬ covered950 b s → ¬ done950 b → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ), j<Flex.headCut i → ∀ (b : BlockJob), (OddFinal.frozen i).jobs[j]?=some b → residual i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ j<87, ∀ b : BlockJob, Ray.terminalPlan.jobs[j]?=some b → rayFront b




theorem assemble (h : Remaining) : Flex.Remaining := by
  refine ⟨h.price,h.osc,?_,?_,
    fun pe i j lt b idx=>Physical.All.toFinite pe i b (h.finiteNonzero pe i j lt b idx),
    fun pe j lt b idx=>toRay pe b (h.rayNonzero pe j lt b idx)⟩
  · intro pe i j b s idx hs lt prev more
    by_cases ready : finiteDone i b
    · exact finitePayment pe i b ready s hs
    · exact h.finitePrice pe i j b s idx hs lt prev more ready
  · intro pe j b s idx hs lt prev more
    by_cases ready : done950 b
    · exact pay950 pe b ready s hs
    · exact h.rayPrice pe j b s idx hs lt prev more ready

theorem Remaining.good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hn : 1≤n) (hl : 339≤logX n) : Good n := (assemble h).good pe n hn hl
#print axioms Remaining.good
end
end K1Next.Wide.Front
