import LegendreP2.Proofs.Q5.PhaseUniform
import LegendreP2.Proofs.K4.SmallPhase

namespace LegendreP2.Proofs.S8PrimaryPhase
open LegendreP2.Skeleton G25 Q5.PhaseUniform K4.SmallPhase

def useTable (R P : ℕ) : Prop :=
  P=R ∧ R ≤ 104060400 ∧ (5000 ≤ R ∨ costOf smallTab R ≠ none)
instance (R P : ℕ) : Decidable (useTable R P) := inferInstanceAs (Decidable (_ ∧ _ ∧ (_ ∨ _)))

/-- The K4 table prices the actual full support when the radius and cutoff agree. -/
def cost (R P : ℕ) : ℚ :=
  if useTable R P then min (phaseCost4 R) (phaseCostU R) else phaseCostU R

theorem nonneg (R P : ℕ) : 0 ≤ cost R P := by
  unfold cost
  split_ifs with h
  · exact le_min (phaseCost4_nonneg R h.2.2) (phaseCostU_nonneg R)
  · exact phaseCostU_nonneg R

theorem bound (R P : ℕ) (hR : 2 ≤ R) (r : BandRow) (n q : ℕ)
    (hn : 0<n) (hq : 0<q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2) :
    gram (gramSupport (R:ℝ) P)^2 * squarePhase r n q (gramSupport (R:ℝ) P) ≤
      ((q:ℝ)/(4*r.delta*(2*n)))*((cost R P:ℝ)*(R:ℝ)^4) := by
  have hu := phase_uniform R (P:ℝ) hR r n q hn hq hd
  unfold cost
  split_ifs with h
  · rcases h with ⟨rfl,hi,ok⟩
    rcases le_total (phaseCost4 P) (phaseCostU P) with small | generic
    · rw [min_eq_left small]
      exact strongPhase4 P ok hi r n q hn hq hd
    · rwa [min_eq_right generic]
  · exact hu

#print axioms bound
end LegendreP2.Proofs.S8PrimaryPhase
