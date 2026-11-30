import LegendreP2.Primes.FiniteCheckpoints
import LegendreP2.Primes.FiniteGridSeven
/-! Extend the certified grid prefix to the strict 60001 reference anchor. -/
set_option maxRecDepth 8192
namespace LegendreP2.Primes
theorem primeH_anchor : (2994996599809844:ℝ) ≤ 1125899906842624 * primeH 60000 ∧
    (1125899906842624:ℝ) * primeH 60000 ≤ 2994996599869845 :=
  anchor_from_state (coversSeven state1000).1
end LegendreP2.Primes
