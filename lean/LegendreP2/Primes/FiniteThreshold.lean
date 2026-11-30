import LegendreP2.Primes.FiniteCheckpoints
import LegendreP2.Primes.FiniteGridSeven
import LegendreP2.Primes.FiniteGridEleven
/-! The strict threshold prefix also gives the inclusive sum since T is composite. -/
namespace LegendreP2.Primes
theorem primeH_threshold : (3316055052661415:ℝ) ≤ 1125899906842624 * primeH 2278383 ∧
    (1125899906842624:ℝ) * primeH 2278383 ≤ 3316055054939799 :=
  threshold_from_state (coversEleven (coversSeven state1000).1).1
end LegendreP2.Primes
