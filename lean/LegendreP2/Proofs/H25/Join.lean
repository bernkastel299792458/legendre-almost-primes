import LegendreP2.Proofs.H25.RowAssembly

/-! S9 §5, L9. Glue disjoint frozen-index payments to the original
existential statement. The finite prefix may provide complete lower rows
separately; no index below the chosen analytic range is computed here. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

theorem lowOuterReceipts (registered : Fin 38 → ℕ → Prop)
    (closed : ∀ i j, registered i j → PaidIndex i j)
    (rest : ∀ i j, j < (packedRow i).codes.length → ¬ registered i j → PaidIndex i j)
    (pe : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (wheel : type_of% wheelCap_sound) (s : LowRow) (hs : s ∈ lowRows) :
    ∃ p : NegativeReceipt, p.check s.band = true ∧
      ∀ n : ℕ, 1 ≤ n → s.band.Contains (logX n) →
        p.Knots s.band n ∧ ∀ b ∈ p.blocks,
          (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
          stepsFit b.lo b.steps b.hi = true ∧ ∀ e ∈ b.steps, singletonPaid s.band n e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin 38 := ⟨j,hj⟩
  exact ⟨frozenReceipt i, rowReceipt_of_partition pe i (registered i) (closed i) (rest i)⟩

example (registered : Fin 38 → ℕ → Prop)
    (closed : ∀ i j, registered i j → PaidIndex i j)
    (rest : ∀ i j, j < (packedRow i).codes.length → ¬ registered i j → PaidIndex i j) :
    type_of% LegendreP2.Skeleton.lowOuterReceipts := lowOuterReceipts registered closed rest

end LegendreP2.Proofs.H25
