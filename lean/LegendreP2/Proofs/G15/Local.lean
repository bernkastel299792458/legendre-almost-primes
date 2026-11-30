import LegendreP2.Proofs.G15.Common

/-! The signed coefficient of an lcm for two squarefree indices, as in
S7 JOINT_PROOF §I and S8 SMOOTH_PROOF. We identify the coefficients by
Möbius inversion after taking their divisor sums. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.G15

private theorem sum_prime_products {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, f p) = ∏ p ∈ n.primeFactors, (1 + f p) := by
  classical
  rw [← Nat.divisors_filter_squarefree_of_squarefree hn, Nat.sum_divisors_filter_squarefree hn.ne_zero,
    Nat.factors_eq, Finset.prod_one_add]
  apply sum_congr rfl
  intro t ht
  rw [t.prod_val, Function.id_def, Nat.primeFactors_prod]
  exact fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)

private theorem sum_dividing {n k : ℕ} (hn : n ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, if d ∣ k then f d else 0) = ∑ d ∈ (n.gcd k).divisors, f d := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [Nat.mem_divisors, hn, Nat.gcd_ne_zero_left hn, Nat.dvd_gcd_iff]

private theorem signedDivisor_prod {d : ℕ} (hd : Squarefree d) :
    signedDivisor d = ∏ p ∈ d.primeFactors, -(p : ℝ) := by
  unfold signedDivisor
  nth_rw 1 [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hd]
  rw [Int.cast_prod]
  conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  simp [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]

private theorem sum_signedDivisor {n : ℕ} (hn : Squarefree n) :
    (∑ d ∈ n.divisors, signedDivisor d) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)) := by
  convert sum_prime_products hn (fun p => -(p : ℝ)) using 1
  · exact sum_congr rfl fun d hd => signedDivisor_prod (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))

private theorem cumulative_fiber (u v n : ℕ) (hn : n ≠ 0) (hu : Squarefree u) (hv : Squarefree v) :
    (∑ m ∈ n.divisors, localFiber u v m) =
      (∏ p ∈ (u.gcd n).primeFactors, (1 - (p : ℝ))) *
         ∏ p ∈ (v.gcd n).primeFactors, (1 - (p : ℝ)) := by
  classical
  rw [← sum_signedDivisor (hu.squarefree_of_dvd (Nat.gcd_dvd_left u n)),
      ← sum_signedDivisor (hv.squarefree_of_dvd (Nat.gcd_dvd_left v n)),
      ← sum_dividing hu.ne_zero, ← sum_dividing hv.ne_zero, sum_mul]
  unfold localFiber
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b hb
  by_cases h₁ : a ∣ n <;> by_cases h₂ : b ∣ n <;>
    simp [Nat.mem_divisors, hn, Nat.lcm_dvd_iff, h₁, h₂]

private theorem lcm_factors {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u.lcm v).primeFactors = u.primeFactors ∪ v.primeFactors := by
  ext p
  have h := (Nat.lcm_pos (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)).ne'
  by_cases hp : p.Prime <;> simp [Nat.mem_primeFactors, hu, hv, h, hp, Nat.Prime.dvd_lcm]

private theorem lcm_squarefree {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
    Squarefree (u.lcm v) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_pos (Nat.pos_of_ne_zero hu.ne_zero)
    (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  intro p
  rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero, Finsupp.sup_apply]
  exact sup_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)

private theorem product_overlap (A B : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ A ∪ B, (if p ∈ A ∩ B then (f p)^2 else f p)) =
    (∏ p ∈ A, f p) * ∏ p ∈ B, f p := by
  classical
  rw [← Finset.prod_union_inter]
  have h : (A ∪ B).filter (· ∈ A ∩ B) = A ∩ B := by ext; simp; tauto
  conv_rhs => rhs; rw [← h, Finset.prod_filter]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  split_ifs <;> ring

private theorem cumulative_local_mark (u v n : ℕ) (hn : n ≠ 0) (hu : Squarefree u) (hv : Squarefree v) :
    (∑ m ∈ n.divisors, if m ∣ Nat.lcm u v then
      ∏ p ∈ m.primeFactors, (if p ∈ u.primeFactors ∩ v.primeFactors
        then (p : ℝ) * (p-2) else -(p : ℝ)) else 0) =
      (∏ p ∈ (u.gcd n).primeFactors, (1 - (p : ℝ))) *
         ∏ p ∈ (v.gcd n).primeFactors, (1 - (p : ℝ)) := by
  classical
  have hl := lcm_squarefree hu hv
  rw [sum_dividing hn, sum_prime_products (hl.squarefree_of_dvd (Nat.gcd_dvd_right n _)),
    Nat.primeFactors_gcd hn hl.ne_zero, lcm_factors hu.ne_zero hv.ne_zero,
    Nat.primeFactors_gcd hu.ne_zero hn, Nat.primeFactors_gcd hv.ne_zero hn,
    ← product_overlap]
  have h : n.primeFactors ∩ (u.primeFactors ∪ v.primeFactors) =
      (u.primeFactors ∩ n.primeFactors) ∪ (v.primeFactors ∩ n.primeFactors) := by
    ext; simp; tauto
  apply prod_congr h
  intro p hp
  have hn' : p ∈ n.primeFactors :=
    (mem_union.mp hp).elim (fun q => (mem_inter.mp q).2) (fun q => (mem_inter.mp q).2)
  by_cases h₁ : p ∈ u.primeFactors <;> by_cases h₂ : p ∈ v.primeFactors <;>
    simp [h₁, h₂, hn'] <;> ring

/-- In a fixed fiber a shared prime contributes `p(p-2)`, including zero at 2. -/
theorem local_fiber (u v m : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    localFiber u v m = if m ∣ Nat.lcm u v then ∏ p ∈ m.primeFactors,
      (if p ∈ u.primeFactors ∩ v.primeFactors then (p : ℝ) * (p-2) else -(p : ℝ)) else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    have h := (lcm_squarefree hu hv).ne_zero
    simp only [zero_dvd_iff, h, ite_false, localFiber]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    simp [(Nat.lcm_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)).ne']
  have h₁ := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n (hn : n > 0) => cumulative_fiber u v n hn.ne' hu hv) m (Nat.pos_of_ne_zero hm)
  have h₂ := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun n (hn : n > 0) => cumulative_local_mark u v n hn.ne' hu hv) m (Nat.pos_of_ne_zero hm)
  exact h₁.symm.trans h₂

end LegendreP2.Proofs.G15
