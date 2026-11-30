import LegendreP2.Proofs.G03.Bridge
import LegendreP2.Primes.DimensionData
import LegendreP2.Primes.ProductSevenGrowth
import LegendreP2.Primes.ProductSmall

/-! I1, L0b §3 steps 4–5. The last F8 dimension scan covers its right
endpoint. Its running cap and moving ratio thus cover the closed finite
range in the skeleton. The seven-tier reciprocal bound suffices for the
lower product after the small-product certificate ends. -/
namespace LegendreP2.Proofs.G03

open Primes.DimensionScan

theorem finiteProductMax (u : ℝ) (hu : 3 ≤ u) (hT : u ≤ 2278383) :
    LegendreInputs.productNorm u ≤ 1 := by
  rw [productNorm_eq]
  have cap := through_2278383.past u hu (by exact_mod_cast hT)
  change ((10000000 : ℝ) * Real.log u) * (1125899906842624 * V u) ≤
    6321373895739039843768 at cap
  have up : Real.log u * V u ≤ 100000/178110 := by linarith only [cap]
  have pos := mul_nonneg (Real.log_nonneg (show 1 ≤ u by linarith)) (Primes.V_pos u).le
  have h := mul_le_mul Primes.exp_euler_bounds.2 up pos (by norm_num)
  unfold productNorm
  linarith only [h]

theorem finiteProductRatio (u v : ℝ) (hu : 3 ≤ u) (huv : u ≤ v)
    (hv : 463181 ≤ v) (hT : v ≤ 2278383) :
    LegendreInputs.productNorm u < (100027/100000) * LegendreInputs.productNorm v := by
  rw [productNorm_eq, productNorm_eq]
  have h := through_2278383.dim350 u v hu huv (by
    change (350000 : ℝ) ≤ v
    linarith) (by exact_mod_cast hT)
  unfold mass at h
  norm_num only [L, Q, Nat.cast_ofNat] at h
  have hr : Real.log u * V u < (100027/100000 : ℝ) * (Real.log v * V v) := by
    linarith only [h]
  have hg := mul_lt_mul_of_pos_left hr (Real.exp_pos Real.eulerMascheroniConstant)
  unfold productNorm
  linarith only [hg]

theorem finiteProductUpper (x : ℝ) (hx : 1 < x) (hT : x ≤ 2278383) :
    LegendreInputs.productNorm x ≤ 1 + 1/(2*(Real.log x)^2) := by
  by_cases h : 3 ≤ x
  · exact (finiteProductMax x h hT).trans (le_add_of_nonneg_right (by positivity))
  · rw [productNorm_eq]
    exact Primes.productUpper_small hx (by linarith)

theorem finiteProductLower
    (recip7 : ∀ x : ℝ, Real.exp 7 ≤ x → x ≤ 2278383 →
      |LegendreInputs.Hleft x - LegendreInputs.center x| ≤ (5/2) / (Real.log x)^3)
    (x : ℝ) (hx : 285 ≤ x) (hT : x ≤ 2278383) :
    1 - 1/(2*(Real.log x)^2) ≤ LegendreInputs.productNorm x := by
  rw [productNorm_eq]
  rcases le_total x 1100 with h | h
  · exact Primes.productLower_small hx h
  have he := Primes.exp7_bound.trans h
  have err := recip7 x he hT
  rw [error_eq] at err
  have env := (Primes.productNorm_enclosure (by linarith : 1 < x) err).1
  have hl := (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr he
  have hl0 := Real.log_pos (by linarith : 1 < x)
  have fee : (5/2 : ℝ)/(Real.log x)^3 ≤ 1/(2*(Real.log x)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (show 0 ≤ Real.log x - 5 by linarith) (sq_nonneg (Real.log x))]
  exact (sub_le_sub_left fee 1).trans ((Real.one_sub_le_exp_neg _).trans env)

end LegendreP2.Proofs.G03
