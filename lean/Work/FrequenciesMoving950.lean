import FrequenciesBounded
import PrimeAlternative.MovingTables.All950
namespace K1Next.Wide.FrequenciesMoving950
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
def tickets : Local.Receipts where
  finite := FrequenciesBounded.tickets.finite
  finitePays := FrequenciesBounded.tickets.finitePays
  ray j := 20≤j ∧ j≤77
  rayPays pe i b eq ready := by
    have id : PrimeAlternative.MovingTables.All950.job i=b := by unfold PrimeAlternative.MovingTables.All950.job PrimeAlternative.MovingTables.GE950J69.job DC950_0.job;rw [eq];rfl
    exact id ▸ PrimeAlternative.MovingTables.All950.oscillation pe i ready.1 ready.2
abbrev Remaining := Local.Remaining tickets
theorem good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n)
    (hl : 339≤logX n) : Good n := h.good pe n hn hl
#print axioms good
end
end K1Next.Wide.FrequenciesMoving950
