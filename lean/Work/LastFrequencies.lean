import FrequenciesAllOdd
namespace K1Next.Wide.LastFrequencies
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def Claim (r : BandRow) (p : OuterPlan) (bottom top : ℕ) : Prop :=
 ∀ j, bottom≤j → j≤top → ∀ b, p.jobs[j]?=some b → OscillationJob r b
theorem all565 (pe : LegendreInputs.PrimeEstimates) (new : Claim r565 plan565 16 39)
    (j : ℕ) (small : j<161) (b : BlockJob) (idx : plan565.jobs[j]?=some b) : OscillationJob r565 b := by
  have check : ∀ i : Fin 161, i.val ∈ FrequenciesAllFiniteOdd.row565 ∨ (40 ≤ i.val ∧ i.val ≤ 128) ∨ (16 ≤ i.val ∧ i.val ≤ 39) := by decide +kernel
  rcases check ⟨j,small⟩ with h | h | h
  · exact FrequenciesAllFiniteOdd.osc565 pe j b idx h
  · exact FrequenciesGE.tickets.finitePays pe 0 j b idx (Or.inr h)
  · exact new j h.1 h.2 b idx
theorem all625 (pe : LegendreInputs.PrimeEstimates) (new : Claim r625 plan625 11 32)
    (j : ℕ) (small : j<139) (b : BlockJob) (idx : plan625.jobs[j]?=some b) : OscillationJob r625 b := by
  have check : ∀ i : Fin 139, i.val ∈ FrequenciesAllFiniteOdd.row625 ∨ (33 ≤ i.val ∧ i.val ≤ 118) ∨ (11 ≤ i.val ∧ i.val ≤ 32) := by decide +kernel
  rcases check ⟨j,small⟩ with h | h | h
  · exact FrequenciesAllFiniteOdd.osc625 pe j b idx h
  · exact FrequenciesGE.tickets.finitePays pe 1 j b idx (Or.inr h)
  · exact new j h.1 h.2 b idx
theorem all950 (pe : LegendreInputs.PrimeEstimates) (new : Claim Ray.r Ray.terminalPlan 7 19)
    (j : ℕ) (small : j<87) (b : BlockJob) (idx : Ray.terminalPlan.jobs[j]?=some b) : OscillationJob Ray.r b := by
  have check : ∀ i : Fin 87, i.val ∈ RayOdd.Paid.indices ∨ (20 ≤ i.val ∧ i.val ≤ 77) ∨ (7 ≤ i.val ∧ i.val ≤ 19) := by decide +kernel
  rcases check ⟨j,small⟩ with h | h | h
  · exact FrequenciesAllOdd.tickets.rayPays pe j b idx (Or.inr h)
  · exact FrequenciesAllOdd.tickets.rayPays pe j b idx (Or.inl h)
  · exact new j h.1 h.2 b idx
#print axioms all565
#print axioms all625
#print axioms all950
end
end K1Next.Wide.LastFrequencies

