import Mathlib

/-! S7 coefficient moments. Integer receipts for a multiplicative prime
prefix, rounded upwards at each local factor. -/
namespace LegendreP2.Proofs.H28.EulerPrefix
open Finset
noncomputable section

def Step (s : ℕ → ℕ) (k : ℕ) : Prop :=
  s k ≤ s (k+1) ∧ (k.Prime → 11 < k →
    s k * (k*(k-1)+2) ≤ s (k+1) * (k*(k-1)))

instance (s : ℕ → ℕ) (k : ℕ) : Decidable (Step s k) := by unfold Step; infer_instance

theorem prefixBound (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p)
    (s : ℕ → ℕ) (B : ℕ) (hs : 10^9 ≤ s 0) (checked : ∀ k < B, Step s k) :
    (∏ p ∈ T.filter (· < B), (1+2/((p:ℝ)*(p-1)))) ≤ (s B:ℝ)/10^9 := by
  induction B with
  | zero =>
    simp only [Nat.not_lt_zero,filter_false,prod_empty]
    exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast hs)
  | succ k ih =>
    have prev := ih (fun j hj => checked j (by omega))
    obtain ⟨grow,valid⟩ := checked k (by omega)
    have ident (kIn : k ∈ T) : T.filter (· < k+1) = insert k (T.filter (· < k)) := by
      ext n
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨t,l⟩; by_cases e : n = k
        · exact Or.inl e
        · exact Or.inr ⟨t,by omega⟩
      · rintro (rfl|⟨t,l⟩)
        · exact ⟨kIn,by omega⟩
        · exact ⟨t,by omega⟩
    by_cases kIn : k ∈ T
    · rw [ident kIn,prod_insert (by simp)]
      have hpos : (1:ℝ) < k := by exact_mod_cast (pr k kIn).1.one_lt
      have hd : 0 < (k:ℝ)*(k-1) := mul_pos (by linarith) (by linarith)
      have h : ((s k * (k*(k-1)+2) : ℕ):ℝ) ≤ ((s (k+1) * (k*(k-1)) : ℕ):ℝ) := by
        exact_mod_cast valid (pr k kIn).1 (pr k kIn).2
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub (pr k kIn).1.one_lt.le,
        Nat.cast_one] at h
      apply (mul_le_mul_of_nonneg_left prev (by positivity)).trans
      rw [one_add_div hd.ne']
      apply (le_div_iff₀ (by norm_num)).mpr
      rw [mul_assoc,div_mul_cancel₀ _ (by norm_num),div_mul_eq_mul_div]
      exact (div_le_iff₀ hd).mpr (by linarith only [h])
    · have ident' : T.filter (· < k+1) = T.filter (· < k) := by
        ext n
        simp only [mem_filter]
        exact ⟨fun ⟨t,l⟩ => ⟨t,by have : n ≠ k := fun h => kIn (h ▸ t); omega⟩,
               fun ⟨t,l⟩ => ⟨t,by omega⟩⟩
      rw [ident']
      exact prev.trans (div_le_div_of_nonneg_right (by exact_mod_cast grow) (by norm_num))

end
end LegendreP2.Proofs.H28.EulerPrefix
