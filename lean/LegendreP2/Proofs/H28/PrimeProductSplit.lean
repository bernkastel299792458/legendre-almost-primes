import LegendreP2.Proofs.H28.MeanAxis

/-! Split a finite Euler product at the prime divisors of the wheel modulus. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem factorSplit (f : ℕ → ℝ) {n N : ℕ} (np : 0 < n) (hi : n ≤ N) :
    (∏ p ∈ n.primeFactors, f p) = (∏ p ∈ (n.gcd 210).primeFactors, f p) *
      primeProduct (fun p => f p-1) (largePrimes N) n := by
  have small : (n.gcd 210).primeFactors = n.primeFactors.filter (· ∣ 210) := by
    ext p
    simp only [Nat.mem_primeFactors,Nat.dvd_gcd_iff,mem_filter]
    have nz := np.ne'
    have ng : n.gcd 210 ≠ 0 := Nat.gcd_ne_zero_left nz
    tauto
  have large : (largePrimes N).filter (· ∣ n) = n.primeFactors.filter (fun p => ¬p ∣ 210) := by
    ext p
    simp only [largePrimes,mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,prime,big⟩,dvd⟩
      exact ⟨⟨prime,dvd,np.ne'⟩,big⟩
    · rintro ⟨⟨prime,dvd,_⟩,big⟩
      exact ⟨⟨⟨prime.pos,(Nat.le_of_dvd np dvd).trans hi⟩,prime,big⟩,dvd⟩
  have tail : primeProduct (fun p => f p-1) (largePrimes N) n =
      ∏ p ∈ (largePrimes N).filter (· ∣ n), f p := by
    unfold primeProduct
    rw [prod_filter]
    apply prod_congr rfl
    intro p _; split <;> ring
  rw [small,tail,large,prod_filter_mul_prod_filter_not]

#print axioms factorSplit
end
end LegendreP2.Proofs.H28
