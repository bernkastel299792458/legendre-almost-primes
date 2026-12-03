import LocalRegister
namespace K1Next.Wide.Local
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 H28 K1Tail K1Assembly
open Certified OddFees Physical Physical.All Front
noncomputable section
structure PriceReceipts where
  finite : Fin 2 → ℕ → Prop
  ray : ℕ → Prop
  finitePays : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob),
    (OddFinal.frozen i).jobs[j]?=some b → finite i j → ∀ s∈b.block.steps,PrimeHeightJob (finiteRow i) b s
  rayPays : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob),
    Ray.terminalPlan.jobs[j]?=some b → ray j → ∀ s∈b.block.steps,PrimeHeightJob Ray.r b s

structure WithPrices (receipts : Receipts) (p : PriceReceipts) : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
    OscillationJob (Q4.k1Row i.val) b
  finitePrice : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ) (b : BlockJob) (s : AbelStep),
    (K1Next.OddFinal.frozen i).jobs[j]?=some b → s∈b.block.steps → j<Flex.headCut i → ¬ FullSquares.finiteCovered i b s → ¬ fresh i b s → ¬ finiteDone i b → ¬ p.finite i j → PrimeHeightJob (finiteRow i) b s
  rayPrice : LegendreInputs.PrimeEstimates → ∀ (j : ℕ) (b : BlockJob) (s : AbelStep),
    Ray.terminalPlan.jobs[j]?=some b → s∈b.block.steps → j<87 → ¬ FullSquares.cover950 b s → ¬ covered950 b s → ¬ done950 b → ¬ p.ray j → PrimeHeightJob Ray.r b s
  finiteNonzero : LegendreInputs.PrimeEstimates → ∀ (i : Fin 2) (j : ℕ), j<Flex.headCut i → ∀ (b : BlockJob), (OddFinal.frozen i).jobs[j]?=some b → ¬ receipts.finite i j → residual i b
  rayNonzero : LegendreInputs.PrimeEstimates → ∀ j<87, ∀ b : BlockJob, Ray.terminalPlan.jobs[j]?=some b → ¬ receipts.ray j → rayFront b

theorem WithPrices.remaining {o : Receipts} {p : PriceReceipts} (h : WithPrices o p) : Remaining o where
  price := h.price
  osc := h.osc
  finiteNonzero := h.finiteNonzero
  rayNonzero := h.rayNonzero
  finitePrice pe i j b s idx hs low prev extra odd := by
    by_cases h0 : p.finite i j
    · exact p.finitePays pe i j b idx h0 s hs
    · exact h.finitePrice pe i j b s idx hs low prev extra odd h0
  rayPrice pe j b s idx hs low prev extra odd := by
    by_cases h0 : p.ray j
    · exact p.rayPays pe j b idx h0 s hs
    · exact h.rayPrice pe j b s idx hs low prev extra odd h0
theorem WithPrices.good {o : Receipts} {p : PriceReceipts} (h : WithPrices o p)
    (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (hl : 339≤logX n) : Good n :=
  h.remaining.good pe n hn hl
#print axioms WithPrices.good
end
end K1Next.Wide.Local
