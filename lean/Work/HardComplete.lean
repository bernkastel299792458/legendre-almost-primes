import HardRows
import PrimeAlternative.LcmTables.All565
import PrimeAlternative.LcmTables.All625
import PrimeAlternative.LcmTables.All950
namespace K1Next.Wide.HardComplete
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 K1Tail LastFrequencies
noncomputable section
set_option maxHeartbeats 0
def complete : HardRows.Frequencies where
  row565 pe j low high b idx := by
    have eq : PrimeAlternative.LcmTables.All565.job j=b := by
      change plan565.jobs[j]?.getD job565_0=b
      rw [idx];rfl
    exact eq ▸ PrimeAlternative.LcmTables.All565.oscillation pe j low high
  row625 pe j low high b idx := by
    have eq : PrimeAlternative.LcmTables.All625.job j=b := by
      change plan625.jobs[j]?.getD job565_0=b
      rw [idx];rfl
    exact eq ▸ PrimeAlternative.LcmTables.All625.oscillation pe j low high
  row950 pe j low high b idx := by
    have eq : PrimeAlternative.LcmTables.All950.job j=b := by
      change Ray.terminalPlan.jobs[j]?.getD job565_0=b
      rw [idx];rfl
    exact eq ▸ PrimeAlternative.LcmTables.All950.oscillation pe j low high

theorem good (pe : LegendreInputs.PrimeEstimates) (n : ℕ) (hn : 1≤n) (lo : 565≤logX n) : Good n :=
  HardRows.good pe complete n hn lo
#print axioms good
end
end K1Next.Wide.HardComplete
