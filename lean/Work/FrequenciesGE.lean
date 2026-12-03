import FrequenciesAllFiniteOdd
import FrequenciesMoving950
import PrimeAlternative.MovingTables.All565
import PrimeAlternative.MovingTables.All625
namespace K1Next.Wide.FrequenciesGE
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
def tickets : Local.Receipts where
  finite i j := FrequenciesAllFiniteOdd.tickets.finite i j ∨
    (if i=0 then 40≤j ∧ j≤128 else 33≤j ∧ j≤118)
  finitePays pe i j b idx ready := by
    rcases ready with h | h
    · exact FrequenciesAllFiniteOdd.tickets.finitePays pe i j b idx h
    · fin_cases i
      · change plan565.jobs[j]?=some b at idx
        have id : PrimeAlternative.MovingTables.All565.job j=b := by change plan565.jobs[j]?.getD job565_0=b;rw [idx];rfl
        exact id ▸ PrimeAlternative.MovingTables.All565.oscillation pe j h.1 h.2
      · change plan625.jobs[j]?=some b at idx
        have id : PrimeAlternative.MovingTables.All625.job j=b := by change plan625.jobs[j]?.getD job565_0=b;rw [idx];rfl
        exact id ▸ PrimeAlternative.MovingTables.All625.oscillation pe j h.1 h.2
  ray := FrequenciesMoving950.tickets.ray
  rayPays := FrequenciesMoving950.tickets.rayPays
abbrev Remaining := Local.Remaining tickets
theorem good (h : Remaining) (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n)
    (hl : 339≤logX n) : Good n := h.good pe n hn hl
#print axioms good
end
end K1Next.Wide.FrequenciesGE

