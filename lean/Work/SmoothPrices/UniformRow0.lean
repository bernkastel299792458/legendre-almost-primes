import SmoothPrices.AllRow0
import SmoothPrices.UniformRows
namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final K1Assembly
noncomputable section

theorem row0 (pe : LegendreInputs.PrimeEstimates) (osc : ∀(j : ℕ) (b : BlockJob),
    (multiPlan 0).jobs[j]?=some b → b.model≠.pointwise → OscillationJob Row0.r (job b))
    (n : ℕ) (hn : 1≤n) (hc : Row0.r.Contains (logX n)) : Good n :=
  Ledger.good pe Row0.r (Q4.k1Row_mem 0 (by decide)) (plan (base 0)) (debit 0)
    (admissible 0) (checked 0) (strict 0) (price (Row0.fullPrice pe))
    (fromOriginal (multiPlan 0) (values 0) osc) n hn hc
#print axioms row0
end
end K1Next.SmoothPrices.Uniform
