import LegendreP2.Primes.ProductSmall
import LegendreP2.Primes.ProductSevenGrowth

/-! F8 / P2. The 7-log reciprocal tier already gives both absolute
products from exp(7) onwards. The remaining 1099 integer rows are checked. -/
namespace LegendreP2.Primes

theorem productUpper_of_endpoint7 (ha : endpointBudget 7 (5/2)) : productUpper := by
  intro x hx
  rcases le_total x 1100 with h | h
  · exact productUpper_small hx h
  · exact (absolute_from_log7 ha (exp7_bound.trans h)).2

theorem productLower_of_endpoint7 (ha : endpointBudget 7 (5/2)) : productLower := by
  intro x hx
  rcases le_total x 1100 with h | h
  · exact productLower_small hx h
  · exact (absolute_from_log7 ha (exp7_bound.trans h)).1

end LegendreP2.Primes
