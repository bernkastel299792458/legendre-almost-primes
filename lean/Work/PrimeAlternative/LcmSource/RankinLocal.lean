import PrimeAlternative.LcmSource.RankinHead
import PrimeAlternative.LcmSource.RankinAxis
import MaskBasis

/-! S7 F-SQ. Rational receipts for primes dividing the wheel modulus.
The terminal bin uses the unit Selberg bound. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

def rationalColors (z : ℕ → ℚ) (s : ℕ) := ∏ p ∈ s.primeFactors, (2+z p)

theorem rankSmallColors (d s : ℕ) (dp : 0 < d) (sd : s ∣ 210) (z : ℕ → ℚ)
    (roots : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ z p ∧ 1 ≤ p*(z p)^d) :
    lcmColors s (fun p => (p:ℝ)^(-(1/(d:ℝ)))) ≤ (rationalColors z s:ℝ) := by
  unfold lcmColors rationalColors
  push_cast
  apply prod_le_prod₀
  · intro p hp
    have := Real.rpow_nonneg (Nat.cast_nonneg p) (-(1/(d:ℝ)))
    linarith
  · intro p hp
    have data := roots p (Nat.primeFactors_mono sd (by decide) hp)
    exact add_le_add le_rfl (reciprocalPowerCap p d dp (Nat.prime_of_mem_primeFactors hp).pos _
      data.1 data.2)

theorem rankPrefixReceipt (d m : ℕ) (z w upperPrefix : ℕ → ℚ) (cap : ℚ)
    (dp : 0 < d) (cp : 0≤cap) (roots : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ z p ∧ 1 ≤ p*(z p)^d)
    (wp : ∀ s ∈ (210:ℕ).divisors, 0 ≤ w s) (base : ∀ n : ℕ, classPrefix w n ≤ cap*n)
    (known : ∀ s ∈ (210:ℕ).divisors, coprimePrefix m s ≤ upperPrefix s)
    (checks : ∀ s ∈ (210:ℕ).divisors,
      rationalColors z s*(((s:ℚ)/s.totient)*upperPrefix s)^2 ≤ scaleClass w s)
    (R C : ℝ) (r : 1 < R) (N : ℕ) (np : 0 < N) (J : Finset ℕ)
    (axis : ∀ a ∈ J, a ∈ gramSupport R C ∧ R ≤ ((a:ℕ):ℝ)*m ∧ a ≤ N) :
    (gram (gramSupport R C))^2*(∑ a ∈ J, lcmColors a (fun p => (p:ℝ)^(-(1/(d:ℝ))))*
      (selbergCoeff (gramSupport R C) a)^2) ≤ (↑(cap/axisScale):ℝ)*N*
      (∏ p ∈ largePrimes N, (1+rankExcess (1/(d:ℝ)) p/p))*(1+(8/35)*Real.log N) := by
  apply selbergRankinAxis R C _ r m N J (scaleClass w) _ (div_nonneg cp (by norm_num)) np
    (fun s hs => div_nonneg (wp s hs) (by norm_num)) (fun n => scaleClass_prefix w cap n (base n)) _ axis
  intro s hs
  have f0 : 0 ≤ coprimePrefix m s := sum_nonneg (fun _ _ => by positivity)
  have lb := rankSmallColors d s dp (Nat.dvd_of_mem_divisors hs) z roots
  have c0 : 0 ≤ lcmColors s (fun p => (p:ℝ)^(-(1/(d:ℝ)))) := by
    apply prod_nonneg; intro p _
    have := Real.rpow_nonneg (Nat.cast_nonneg p) (-(1/(d:ℝ))); linarith
  have a : 0 ≤ (s:ℝ)/s.totient := by positivity
  have upper : (coprimePrefix m s:ℝ) ≤ upperPrefix s := by exact_mod_cast known s hs
  have pow := pow_le_pow_left₀ (mul_nonneg a (by exact_mod_cast f0))
    (mul_le_mul_of_nonneg_left upper a) 2
  apply (mul_le_mul lb pow (sq_nonneg _) (c0.trans lb)).trans
  have rational := (Rat.cast_le (K:=ℝ)).mpr (checks s hs)
  push_cast at rational
  exact rational

theorem rankUnitReceipt (d : ℕ) (z w : ℕ → ℚ) (cap : ℚ) (dp : 0 < d) (cp : 0≤cap)
    (roots : ∀ p ∈ (210:ℕ).primeFactors, 0 ≤ z p ∧ 1 ≤ p*(z p)^d)
    (wp : ∀ s ∈ (210:ℕ).divisors, 0 ≤ w s) (base : ∀ n : ℕ, classPrefix w n ≤ cap*n)
    (checks : ∀ s ∈ (210:ℕ).divisors, rationalColors z s ≤ scaleClass w s)
    (R C : ℝ) (N : ℕ) (np : 0 < N) (J : Finset ℕ)
    (axis : ∀ a ∈ J, a ∈ gramSupport R C ∧ a ≤ N)
    (unit : ∀ a ∈ J, |selbergCoeff (gramSupport R C) a| ≤ 1) :
    (∑ a ∈ J, lcmColors a (fun p => (p:ℝ)^(-(1/(d:ℝ))))*(selbergCoeff (gramSupport R C) a)^2) ≤
      (↑(cap/axisScale):ℝ)*N*(∏ p ∈ largePrimes N, (1+rankExcess (1/(d:ℝ)) p/p))*(1+(8/35)*Real.log N) := by
  apply unitRankinAxis R C _ N J (scaleClass w) _ (div_nonneg cp (by norm_num)) np
    (fun s hs => div_nonneg (wp s hs) (by norm_num)) (fun n => scaleClass_prefix w cap n (base n)) _ axis unit
  intro s hs
  exact (rankSmallColors d s dp (Nat.dvd_of_mem_divisors hs) z roots).trans (by exact_mod_cast checks s hs)

#print axioms rankPrefixReceipt
#print axioms rankUnitReceipt
end
end LegendreP2.Proofs.H28
