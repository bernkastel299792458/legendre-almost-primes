import LegendreP2.Primes.Abel
import LegendreP2.Primes.Bounds
import LegendreP2.Primes.Checks
import LegendreP2.Primes.Count
import LegendreP2.Primes.DimensionData
import LegendreP2.Primes.EndpointGrid
import LegendreP2.Primes.ProductFinite
import LegendreP2.Primes.FiniteAnchor
import LegendreP2.Primes.Reciprocal
import LegendreP2.Primes.GridMertens
import LegendreP2.Primes.HalfBox
import LegendreP2.Primes.ProductFromSeven
import LegendreP2.Primes.SmallEndpoints

/-! F8 / P1–P4. Certificate-facing estimates from the single journal input.
The prime-counting estimate and all finite arithmetic checks are unconditional. -/
namespace LegendreP2.Primes

theorem product_bounds (h : Dusart56) : productUpper ∧ productLower :=
  ⟨productUpper_of_endpoint7 (endpoint_budgets h).1,
    productLower_of_endpoint7 (endpoint_budgets h).1⟩

theorem absolute_V_upper (h : Dusart56) {x : ℝ} (hx : 1 < x) :
    V x ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 + 1/(2*(Real.log x)^2)) :=
  V_upper_of_normalized (product_bounds h).1 hx

theorem absolute_V_lower (h : Dusart56) {x : ℝ} (hx : 285 ≤ x) :
    Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 - 1/(2*(Real.log x)^2)) ≤ V x :=
  V_lower_of_normalized (product_bounds h).2 hx

theorem dimension_budgets (h : Dusart56) :
    dimension 100000 1.00028 ∧ dimension 350000 1.00027 ∧
    dimension 463181 1.00027 ∧ dimension 4000000000 1.0001 := by
  have d := dimension350000 h checked_finiteMaximum checked_finiteDimension350000
  exact ⟨dimension100000 h checked_finiteMaximum checked_finiteDimension100000, d,
    fun u v hu huv hv => d u v hu huv (by linarith), dimension4b h checked_finiteMaximum⟩

theorem frozen_mixed_dimension (h : Dusart56) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * mixedPotential 463181 s ≤ 1.00027 * (t * mixedPotential 463181 t) :=
  mixed_dimension (by norm_num) (by norm_num) (dimension_budgets h).2.2.1 hs hst

end LegendreP2.Primes
