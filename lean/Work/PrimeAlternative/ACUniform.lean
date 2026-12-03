import PrimeAlternative.PhysicalAC

namespace PrimeAlternative.PhysicalAC
open LegendreP2.Skeleton LegendreP2.Proofs G28 Real Finset
noncomputable section
private theorem fee_price {k K : ℕ} (hk : k ∈ Icc 1 K) :
    0 ≤ vaalerW (k/(K+1:ℝ))/(Real.pi*k) ∧ vaalerW (k/(K+1:ℝ))/(Real.pi*k) ≤ (k:ℝ)⁻¹ ∧
    0 ≤ (1-k/(K+1:ℝ))/(K+1:ℝ) ∧ (1-k/(K+1:ℝ))/(K+1:ℝ) ≤ (K+1:ℝ)⁻¹ := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt lo)
  have kl : (k:ℝ) < K+1 := by exact_mod_cast (Nat.lt_succ_of_le hi)
  have pos : 0 < (K+1:ℝ) := by positivity
  have z : k/(K+1:ℝ) ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos kp pos,(div_lt_one pos).mpr kl⟩
  have w := G17.vaalerBound.1 _ z
  refine ⟨div_nonneg w.1 (mul_nonneg Real.pi_pos.le kp.le), ?_, by exact div_nonneg (sub_nonneg.mpr z.2.le) pos.le, ?_⟩
  · rw [← one_div]
    exact div_le_div₀ (by norm_num) w.2 kp
      (by nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le kp.le,kp])
  · rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith only [z.1]) pos.le

theorem ac_uniform {ι : Type*} (a : HardSignal ι) (x h : ℝ) (K : ℕ) (A : ℝ) (ap : 0≤A)
    (one : ∀ k∈Icc 1 K, ∀ y : ℝ, y=x ∨ y=x+h → ‖a.transform a.weight y k‖ ≤ A)
    (two : ∀ k∈Icc 1 K, ∀ y : ℝ, y=x ∨ y=x+h → ‖a.transform (fun i => |a.weight i|) y k‖ ≤ A) :
    a.ac x h K ≤ 2*(2+log K)*A := by
  let J := (K+1:ℝ)
  have each (k : ℕ) (hk : k ∈ Icc 1 K) := fee_price hk
  have harmonic_bound : (∑ k ∈ Icc 1 K, (k:ℝ)⁻¹) ≤ 1+log K := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K
  have ave : (∑ _k ∈ Icc 1 K, J⁻¹) ≤ 1 := by
    simp only [sum_const, Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul]
    change (K:ℝ)*(K+1:ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    linarith
  calc
    a.ac x h K ≤ ∑ k ∈ Icc 1 K, ((k:ℝ)⁻¹ + J⁻¹)*(2*A) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨v0,v,f0,f⟩ := each k hk
      have sz := (norm_sub_le _ _).trans (add_le_add (one k hk x (Or.inl rfl)) (one k hk (x+h) (Or.inr rfl)))
      have az := add_le_add (two k hk x (Or.inl rfl)) (two k hk (x+h) (Or.inr rfl))
      rw [two_mul,add_mul]
      exact add_le_add (mul_le_mul v sz (norm_nonneg _) (by positivity))
        (mul_le_mul f az (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by dsimp [J]; positivity))
    _ = ((∑ k ∈ Icc 1 K,(k:ℝ)⁻¹)+(∑ _k ∈ Icc 1 K,J⁻¹))*(2*A) := by
      rw [← sum_add_distrib, sum_mul]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (add_le_add harmonic_bound ave) ap]

#print axioms ac_uniform
end
end PrimeAlternative.PhysicalAC
