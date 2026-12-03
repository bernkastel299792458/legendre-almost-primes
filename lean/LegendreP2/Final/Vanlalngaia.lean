import LegendreP2.Final.S8Progress
import LegendreP2.Primes.Vanlalngaia

namespace LegendreP2.Vanlalngaia

/-- The almost-prime Legendre theorem assuming Vanlalngaia (2017), Corollary 20,
displays three and four. -/
theorem main (h : Corollary20) : LegendreAlmostPrime :=
  S8Progress.fromEstimates (primeEstimates h)

end LegendreP2.Vanlalngaia
