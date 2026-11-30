import LegendreP2.Proofs.G25.PairPrice
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S9 §5. A fixed alternative Selberg support for long quotient windows
in [46,50]. The rational checks bound the actual denominator and the
coefficient of each possible residual prime, with a common amplitude. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset

private def support : Finset ℕ :=
  (range 1200).filter fun d => 0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, p < 600

private theorem support_eq : gramSupport 1200 600 = support := by
  ext d
  simp only [gramSupport, support, Nat.ceil_ofNat, mem_filter]
  norm_cast

private def fastPhi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)

private def invPhi (j : ℕ) : ℚ := (fastPhi j : ℚ)⁻¹

private def coeffCap (p : ℕ) : ℚ :=
  (p / (831/100 : ℚ)) * ∑ j ∈ support.filter (p ∣ ·), invPhi j

private def logCap (p : ℕ) : ℚ :=
  let k := p.log2
  (k:ℚ)*(7/10) + (p:ℚ)/2^k - 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gramCheck : (831/100 : ℚ) ≤ ∑ j ∈ support, invPhi j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem primeCheck : ∀ p ∈ (support.filter fun p => 69 ≤ p ∧ p.Prime),
    coeffCap p ≤ 1 ∧ logCap p / (119/5) - 23/1000 ≤ (685/1000)*(1-coeffCap p)^2 := by
  decide +kernel

private theorem castInv (j : ℕ) : (invPhi j : ℝ) = (j.totient : ℝ)⁻¹ := by
  simp only [invPhi, Rat.cast_inv, Rat.cast_natCast, fastPhi, ← Nat.totient_eq_div_primeFactors_mul]

theorem fixedSquare_gram : (831/100 : ℝ) ≤ gram (gramSupport 1200 600) := by
  rw [support_eq, gram]
  simpa only [Rat.cast_sum, castInv, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr gramCheck

private theorem logCap_sound (p : ℕ) (hp : 0 < p) : Real.log p ≤ (logCap p : ℝ) := by
  let k := p.log2
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < p/2^k)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  have htwo : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have hk := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) k)
  change _ ≤ (((k:ℚ)*(7/10) + (p:ℚ)/2^k - 1 : ℚ):ℝ)
  push_cast
  linarith only [h,hk]

private theorem coeff_le (p : ℕ) :
    |selbergCoeff (gramSupport 1200 600) p| ≤ (coeffCap p : ℝ) := by
  have hg := fixedSquare_gram
  rw [support_eq] at hg ⊢
  have hgpos : 0 < gram support := by linarith
  let T := support.filter (p ∣ ·)
  have approx (j : ℕ) :
      |(ArithmeticFunction.moebius (j/p) : ℝ) * ArithmeticFunction.moebius j /
        (gram support * j.totient)| ≤ (j.totient : ℝ)⁻¹ / (831/100) := by
    have mo (v : ℕ) : |(ArithmeticFunction.moebius v : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := v))
    rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hgpos.le (Nat.cast_nonneg _))]
    calc
      _ ≤ 1 / (gram support * (j.totient:ℝ)) := div_le_div_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul (mo (j/p)) (mo j) (abs_nonneg _) zero_le_one)
        (by positivity)
      _ = (j.totient:ℝ)⁻¹ / gram support := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hg
  unfold selbergCoeff coeffCap
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  push_cast
  simp only [castInv]
  calc
    _ ≤ (p:ℝ) * ∑ j ∈ T, ((j.totient:ℝ)⁻¹ / (831/100)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => approx j))
    _ = _ := by rw [← sum_div]; ring

theorem fixedSquare_pair_zero (k : Greaves) (q p : ℕ) (hz : 69 ≤ k.z)
    (hw : k.w p ≤ Real.log p/(119/5)-23/1000)
    (hp : p ∈ pairSupport k (gramSupport 1200 600) q) :
    pairCoeff k (gramSupport 1200 600) (685/1000) p = 0 := by
  obtain ⟨hs, hprime, hpz, _⟩ := mem_filter.mp hp
  rw [support_eq] at hs
  have hp69 : 69 ≤ p := by exact_mod_cast hz.trans hpz
  obtain ⟨hx, hprice⟩ := primeCheck p (mem_filter.mpr ⟨hs, hp69, hprime⟩)
  have hx' : (coeffCap p : ℝ) ≤ 1 := by exact_mod_cast hx
  have hprice' : (logCap p:ℝ)/(119/5)-23/1000 ≤ (685/1000)*(1-(coeffCap p:ℝ))^2 := by
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hprice
  have hcoef := (abs_le.mp (coeff_le p)).1
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hx')
    (by linarith only [hcoef] : 1-(coeffCap p:ℝ) ≤ 1+selbergCoeff (gramSupport 1200 600) p) 2
  have hl := logCap_sound p hprime.pos
  change max 0 _ = 0
  apply max_eq_left
  linarith only [hw,hprice',hsq,hl]

end LegendreP2.Proofs.G25
