import LegendreP2.Proofs.H28.MomentTransfer
import LegendreP2.Proofs.G15.Euler
import LegendreP2.Proofs.G28.GramMass

/-! S7 JOINT_PROOF §I. Start the moment transfer at the sixteen squarefree
wheel classes and identify the zeroth weight with the Gram numerator. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset ArithmeticFunction
noncomputable section

theorem weight_pos (j d : ℕ) : 0 ≤ classWeight j d := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_nonneg (by positivity) (by linarith)

theorem prefix_Icc (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = positivePrefix f n := by
  induction n with
  | zero => simp [positivePrefix]
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; simp [positivePrefix, sum_range_succ]

theorem wheel_invar (j d p m : ℕ) (hp : p.Coprime 210) :
    wheelValue j d (p*m) = wheelValue j d m := by
  have small (q : ℕ) (h : q ∣ 210^2) : q ∣ p*m ↔ q ∣ m :=
    ⟨(Nat.Coprime.of_dvd_left h (hp.symm.pow_left 2)).dvd_of_dvd_mul_left,
      fun hm => hm.trans (dvd_mul_left m p)⟩
  simp only [wheelValue, hp.gcd_mul_left_cancel m, small 4 (by decide),
    small 9 (by decide), small 25 (by decide), small 49 (by decide)]

theorem wheelClassPrefix (a : ℕ → ℝ) (T : Finset ℕ) (j d N : ℕ) (hd : d ∣ 210)
    (primes : ∀ p ∈ T, p.Prime) (nonneg : ∀ p ∈ T, 0 ≤ a p)
    (cop : ∀ p ∈ T, p.Coprime 210) :
    weightedPrefix (wheelValue j d) a T N ≤
      ((classWeight j d * 8/(35*d)) * ∏ p ∈ T, (1 + a p/p))*N +
      ((classWeight j d * 53/35) * ∏ p ∈ T, (1 + a p/Real.sqrt p))*Real.sqrt N := by
  have h := weight_pos j d
  apply momentTransfer _ _ _ _ _ (by positivity) (by positivity) primes nonneg
    (fun p hp m => wheel_invar _ _ _ _ (cop p hp))
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have dk : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_dvd_of_pos hd (by decide : 0 < 210)
    have hr : 1 ≤ Real.sqrt (k+1 : ℕ) := by
      apply (Real.one_le_sqrt).2
      exact_mod_cast (by omega : 1 ≤ k+1)
    rw [prefix_Icc]
    apply (wheel_prefix_explicit _ _ _ hd).trans
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) h).trans
    calc
      _ = classWeight j d * 8/(35*d) * (k+1 : ℕ) + classWeight j d * 53/35 := by
        field_simp <;> ring
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) hr

/-- The weight needed by the unseparated constant frequency. -/
theorem sigma_weight (u : ℕ) (hu : Squarefree u) :
    (∑ d ∈ u.divisors, (d:ℝ)) / u.totient = classWeight 0 u := by
  have hφ : u.totient = ∏ p ∈ u.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hu,
      Nat.div_self (Nat.pos_of_ne_zero hu.ne_zero), one_mul]
  have hσ : (∑ d ∈ u.divisors, d) = ∏ p ∈ u.primeFactors, (1+p) := by
    rw [← sigma_one_apply, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hu.ne_zero]
    apply prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have one : u.factorization p = 1 := le_antisymm (hu.natFactorization_le_one p)
      (hp'.factorization_pos_of_dvd hu.ne_zero (Nat.dvd_of_mem_primeFactors hp))
    simp [one, sum_range_succ]
  rw [← Nat.cast_sum, hσ, hφ, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have two := (Nat.prime_of_mem_primeFactors hp).two_le
  simp [Nat.cast_sub (by omega : 1 ≤ p)]

#print axioms wheelClassPrefix
#print axioms sigma_weight
end
end LegendreP2.Proofs.H28
