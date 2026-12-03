import FrequenciesGE
import RayOddPaid
namespace K1Next.Wide.FrequenciesAllOdd
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
def tickets : Local.Receipts where
  finite := FrequenciesGE.tickets.finite
  finitePays := FrequenciesGE.tickets.finitePays
  ray j := FrequenciesGE.tickets.ray j ∨ j∈RayOdd.Paid.indices
  rayPays pe i b eq ready := by
    rcases ready with h | h
    · exact FrequenciesGE.tickets.rayPays pe i b eq h
    · have id : RayOdd.Census.job i=b := by unfold RayOdd.Census.job;rw [eq];rfl
      exact id ▸ RayOdd.Paid.allPaid pe i h
abbrev Remaining := Local.Remaining tickets
theorem good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n)
    (hl : 339≤logX n) : Good n := h.good pe n hn hl
#print axioms good
end
end K1Next.Wide.FrequenciesAllOdd

