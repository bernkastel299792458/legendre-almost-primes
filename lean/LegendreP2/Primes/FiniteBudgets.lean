import LegendreP2.Primes.FiniteGridSeven
import LegendreP2.Primes.FiniteGridEleven
import LegendreP2.Primes.FiniteBudgetAssembly

/-! Both finite A budgets after checking all grid rows. -/
namespace LegendreP2.Primes

theorem finite_endpoint_grids
    (hm₁ : (261496:ℝ)/1000000 ≤ mertensConstant)
    (hm₂ : mertensConstant ≤ (261626:ℝ)/1000000) :
    finiteEndpoint 7 (5/2) ∧ finiteEndpoint 11 1 :=
  finite_endpoint_grids_of_covers coversSeven coversEleven hm₁ hm₂

end LegendreP2.Primes
