import LegendreP2.Skeleton.Low

/-! S9 §6. Reciprocal-square budgets for the 30-wheel alternative on [105,108].
The small range is a kernel-checked sum, and the tail uses gaps of at least
two between distinct odd primes. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private def smallPrimes := (Nat.primesLE 1000).filter (110 < ·)

private theorem finite_price :
    (∑ p ∈ smallPrimes, 1/(p : ℚ)^2) ≤ 133/100000 := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 600000 in
  decide +kernel

theorem small_prime_square_sum (S : Finset ℕ)
    (hs : ∀ p ∈ S, 110 < p ∧ p ≤ 1000 ∧ p.Prime) :
    (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 133/100000 := by
  have hsub : S ⊆ smallPrimes := fun p hp =>
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr (hs p hp).2, (hs p hp).1⟩
  have h : (∑ p ∈ smallPrimes, 1/(p : ℝ)^2) ≤ 133/100000 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat] using ((Rat.cast_le (K := ℝ)).mpr finite_price)
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

theorem odd_prime_square_tail (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hs : ∀ p ∈ S, a+2 ≤ p ∧ Odd p) :
    (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 1/(2*(a:ℝ)) := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert p S hmin ih =>
    obtain ⟨hap,hop⟩ := hs p (mem_insert_self ..)
    have hp : 0 < p := by omega
    have hrest := ih p hp (by
      intro q hq
      have hlt := hmin q hq
      have hoq := (hs q (mem_insert_of_mem hq)).2
      refine ⟨?_,hoq⟩
      obtain ⟨j,hj⟩ := hop
      obtain ⟨k,hk⟩ := hoq
      omega)
    rw [sum_insert (fun h => (hmin p h).false)]
    apply (add_le_add (le_refl _) hrest).trans
    have hra : (0:ℝ)<a := by exact_mod_cast ha
    have hrp : (0:ℝ)<p := by exact_mod_cast hp
    have hgap : (a:ℝ)+2 ≤ p := by exact_mod_cast hap
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hgap hrp.le]

end
end LegendreP2.Proofs.G25
