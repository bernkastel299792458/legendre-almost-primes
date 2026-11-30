import LegendreP2.Skeleton.SieveSquare

/-! S7 JOINT_PROOF §I and S8 SMOOTH_PROOF, first lcm moment.
The absolute moment of a fixed pair of squarefree indices factors over its primes. -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G15

/-- Coefficient at a prime in the signed lcm polynomial for two fixed indices. -/
def localMark (u v p : ℕ) : ℝ :=
  if p ∈ u.primeFactors ∩ v.primeFactors then (p : ℝ) * ((p : ℝ) - 2) else -(p : ℝ)

private theorem lcm_squarefree {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v) :
    Squarefree (u.lcm v) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hu.ne_zero hv.ne_zero)
  intro p
  rw [Nat.factorization_lcm hu.ne_zero hv.ne_zero]
  exact sup_le (hu.natFactorization_le_one p) (hv.natFactorization_le_one p)

private theorem lcm_primes {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u.lcm v).primeFactors = u.primeFactors ∪ v.primeFactors := by
  ext p
  by_cases hp : p.Prime
  · simp [Nat.mem_primeFactors, hu, hv, Nat.lcm_ne_zero hu hv, hp, hp.dvd_lcm]
  · simp [Nat.mem_primeFactors, hp]

private theorem sum_divisor_products (n : ℕ) (hn : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, f p) = ∏ p ∈ n.primeFactors, (1 + f p) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_nbij' Nat.primeFactors (fun t => ∏ p ∈ t, p)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)
  · intro t ht
    exact Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  · intro _ _
    rfl

private theorem classWeight_mul_totient (j u : ℕ) (hu : Squarefree u) :
    classWeight j u * (u.totient : ℝ) = ∏ p ∈ u.primeFactors, (1 + (p : ℝ) ^ (j+1)) := by
  have hφ : u.totient = ∏ p ∈ u.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hu,
      Nat.div_self (Nat.pos_of_ne_zero hu.ne_zero), one_mul]
  rw [classWeight, hφ, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hpr : 1 < (p : ℝ) := by exact_mod_cast hp1
  rw [Nat.cast_sub hp1.le, Nat.cast_one, div_mul_cancel₀ _ (by linarith)]

/-- Absolute `j`-moment of the signed prime products on the lcm divisors. -/
theorem local_moment (u v j : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    (∑ m ∈ (Nat.lcm u v).divisors, (m : ℝ)^j * |∏ p ∈ m.primeFactors, localMark u v p|) /
        ((u.totient : ℝ) * v.totient) = classWeight j u * classWeight j v *
        ∏ p ∈ (Nat.gcd u v).primeFactors, sharedDiscount j p := by
  let U := u.primeFactors ∪ v.primeFactors
  let I := u.primeFactors ∩ v.primeFactors
  let A (p : ℕ) := 1 + (p : ℝ)^(j+1)
  let f (p : ℕ) := (p : ℝ)^j * |localMark u v p|
  have hsum : (∑ m ∈ (Nat.lcm u v).divisors,
      (m : ℝ)^j * |∏ p ∈ m.primeFactors, localMark u v p|) = ∏ p ∈ U, (1 + f p) := by
    change _ = ∏ p ∈ u.primeFactors ∪ v.primeFactors, (1 + f p)
    rw [← lcm_primes hu.ne_zero hv.ne_zero, ← sum_divisor_products _ (lcm_squarefree hu hv)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hms := (lcm_squarefree hu hv).squarefree_of_dvd (Nat.mem_divisors.mp hm).1
    have hmprod : (∏ p ∈ m.primeFactors, (p : ℝ)) = m := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hms]
    rw [abs_prod, ← hmprod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hI : I ⊆ U := fun _ hp => Finset.mem_union_left _ (Finset.mem_inter.mp hp).1
  have hfactor (p : ℕ) (hp : p ∈ U) :
      1 + f p = A p * (if p ∈ I then A p * sharedDiscount j p else 1) := by
    have hprime : p.Prime := (Finset.mem_union.mp hp).elim
      (fun h => Nat.prime_of_mem_primeFactors h) (fun h => Nat.prime_of_mem_primeFactors h)
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    by_cases h : p ∈ I
    · have hm : 0 ≤ (p : ℝ) * ((p : ℝ)-2) := mul_nonneg (by positivity) (by linarith)
      simp only [h, f, localMark, show p ∈ u.primeFactors ∩ v.primeFactors from h,
        ite_true, abs_of_nonneg hm, A, sharedDiscount]
      have hne : 1 + (p : ℝ)^(j+1) ≠ 0 := by positivity
      field_simp [hne]
      simp only [pow_succ]
      ring
    · have hs : p ∉ u.primeFactors ∩ v.primeFactors := h
      simp only [f, localMark, h, hs, ite_false, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
        A, pow_succ, mul_one]
  have hφu : 0 < (u.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu.ne_zero.bot_lt
  have hφv : 0 < (v.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv.ne_zero.bot_lt
  rw [hsum, div_eq_iff (mul_ne_zero hφu.ne' hφv.ne'),
    Nat.primeFactors_gcd hu.ne_zero hv.ne_zero]
  calc
    ∏ p ∈ U, (1 + f p) =
        (∏ p ∈ U, A p) * ∏ p ∈ I, (A p * sharedDiscount j p) := by
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_ite_mem,
        Finset.inter_eq_right.mpr hI]
    _ = ((∏ p ∈ u.primeFactors, A p) * ∏ p ∈ v.primeFactors, A p) *
        ∏ p ∈ I, sharedDiscount j p := by
      rw [Finset.prod_mul_distrib, ← mul_assoc]
      rw [show (∏ p ∈ U, A p) * ∏ p ∈ I, A p = _ from
        Finset.prod_union_inter (s₁ := u.primeFactors) (s₂ := v.primeFactors) (f := A)]
    _ = _ := by
      rw [← classWeight_mul_totient j u hu, ← classWeight_mul_totient j v hv]
      ring

end LegendreP2.Proofs.G15
