import LegendreP2.Proofs.G15.Classes

/-! R3 Selberg numerator and S7 JOINT_PROOF §I. Convolve a periodic
wheel weight with the excess factor of each additional prime. A linear
term and a square-root error propagate with different Euler products. -/
namespace LegendreP2.Proofs.H28
open Finset G15
noncomputable section

def primeProduct (a : ℕ → ℝ) (T : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ T, (1 + if p ∣ n then a p else 0)

def weightedPrefix (f a : ℕ → ℝ) (T : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, f n * primeProduct a T n

theorem sum_on_multiples (F : ℕ → ℝ) (N p : ℕ) (hp : 0 < p) :
    ∑ n ∈ (Icc 1 N).filter (p ∣ ·), F n = ∑ m ∈ Icc 1 (N/p), F (p*m) := by
  apply sum_nbij' (fun n => n/p) (fun m => p*m)
  · intro n hn
    obtain ⟨hn,dvd⟩ := mem_filter.mp hn
    obtain ⟨pos,hi⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos dvd) hp, Nat.div_le_div_right hi⟩
  · intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp lo, ?_⟩,dvd_mul_right ..⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hi
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    exact Nat.mul_div_cancel_left m hp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

private theorem prefix_insert (f a : ℕ → ℝ) {T : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hout : p ∉ T) (ht : ∀ q ∈ T, q.Prime)
    (invar : ∀ m, f (p*m) = f m) (N : ℕ) :
    weightedPrefix f a (insert p T) N =
      weightedPrefix f a T N + a p * weightedPrefix f a T (N/p) := by
  classical
  have prod (m : ℕ) : primeProduct a T (p*m) = primeProduct a T m := by
    apply prod_congr rfl
    intro q hq
    have ne : q ≠ p := fun eq => hout (eq ▸ hq)
    have no : ¬q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq (ht q hq) hp).mp h)
    simp [(ht q hq).dvd_mul, no]
  have expand (n : ℕ) : f n * primeProduct a (insert p T) n =
      f n * primeProduct a T n + (if p ∣ n then a p * (f n * primeProduct a T n) else 0) := by
    simp only [primeProduct, prod_insert hout]
    split <;> ring
  unfold weightedPrefix
  simp only [expand, sum_add_distrib]
  congr 1
  rw [← sum_filter, sum_on_multiples _ _ _ hp.pos, mul_sum]
  apply sum_congr rfl
  intro m _
  rw [invar, prod]

theorem momentTransfer (f a : ℕ → ℝ) (T : Finset ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (primes : ∀ p ∈ T, p.Prime)
    (nonneg : ∀ p ∈ T, 0 ≤ a p) (invar : ∀ p ∈ T, ∀ m, f (p*m) = f m)
    (base : ∀ N : ℕ, (∑ n ∈ Icc 1 N, f n) ≤ A*N + B*Real.sqrt N) (N : ℕ) :
    weightedPrefix f a T N ≤
      (A * ∏ p ∈ T, (1 + a p/p))*N +
      (B * ∏ p ∈ T, (1 + a p/Real.sqrt p))*Real.sqrt N := by
  classical
  induction T using Finset.induction_on generalizing N with
  | empty => simpa [weightedPrefix, primeProduct] using base N
  | @insert p T hout ih =>
    have hsub : T ⊆ insert p T := subset_insert _ _
    have hp := primes p (mem_insert_self ..)
    have ha := nonneg p (mem_insert_self ..)
    have ppos : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hh : ∀ n : ℕ, _ := fun n => ih (fun q h => primes q (hsub h))
      (fun q h => nonneg q (hsub h)) (fun q h => invar q (hsub h)) n
    rw [prefix_insert f a hp hout (fun q h => primes q (hsub h)) (invar p (mem_insert_self ..))]
    apply (add_le_add (hh N) (mul_le_mul_of_nonneg_left (hh (N/p)) ha)).trans
    have divBound : ((N/p : ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ ppos).2
      exact_mod_cast Nat.div_mul_le_self N p
    have rootBound := Real.sqrt_le_sqrt divBound
    rw [Real.sqrt_div (Nat.cast_nonneg _)] at rootBound
    have hp₁ : 0 ≤ A * ∏ q ∈ T, (1 + a q / q) := by
      apply mul_nonneg hA (prod_nonneg _)
      intro q hq; have := nonneg q (hsub hq); positivity
    have hp₂ : 0 ≤ B * ∏ q ∈ T, (1 + a q / Real.sqrt q) := by
      apply mul_nonneg hB (prod_nonneg _)
      intro q hq; have := nonneg q (hsub hq); positivity
    apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left divBound hp₁) (mul_le_mul_of_nonneg_left rootBound hp₂)) ha) _).trans_eq
    simp only [prod_insert hout]
    ring

#print axioms momentTransfer
end
end LegendreP2.Proofs.H28
