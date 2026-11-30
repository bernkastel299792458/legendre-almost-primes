import LegendreP2.Proofs.G24.FiniteTail

/-! S9 PROOF §§5–6. Bounds for the part of a prime-square sum beyond the
enumerated prefix and the cofactor contribution after the split. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

private theorem quotientWidth_le (N p : ℕ) (hp : 0 < p) :
    (((2*N+p^2-1)/p^2 : ℕ) : ℝ) ≤ 2*(N:ℝ)/(p:ℝ)^2+1 := by
  let H := (2*N+p^2-1)/p^2
  have hpos : 0 < (p:ℝ)^2 := by positivity
  rw [div_add_one hpos.ne']
  apply (le_div_iff₀ hpos).mpr
  have h : H * p^2 ≤ 2*N+p^2 := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact_mod_cast h

theorem finiteSquareTail_le (N P T : ℕ) (C : ℝ) (A : Finset ℕ) (g : ℕ → ℝ)
    (hP : 0 < P) (hC : 0 ≤ C) (hA : A ⊆ (Nat.primesLE T).filter (P < ·))
    (hg : ∀ p ∈ A, g p ≤ C) :
    (∑ p ∈ A, (((2*N+p^2-1)/p^2 : ℕ):ℝ) * g p) ≤
      (2*(N:ℝ)/(P:ℝ)+((T:ℝ)+1))*C := by
  have sub : A ⊆ range (T+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp (hA hp)).1).1)
  have hcard : (A.card:ℝ) ≤ (T:ℝ)+1 := by
    exact_mod_cast (card_le_card sub).trans_eq (card_range _)
  have htail : (∑ p ∈ A, (1:ℝ)/(p:ℝ)^2) ≤ 1/(P:ℝ) := by
    apply le_trans _ (primeSquareTail_le (T := T) hP)
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p ∈ A, (2*(N:ℝ)/(p:ℝ)^2+1)*C := by
      apply sum_le_sum
      intro p hp
      apply (mul_le_mul_of_nonneg_left (hg p hp) (Nat.cast_nonneg _)).trans
      apply mul_le_mul_of_nonneg_right _ hC
      exact quotientWidth_le N p (by have := (mem_filter.mp (hA hp)).2; omega)
    _ = (2*(N:ℝ)*(∑ p ∈ A, (1:ℝ)/(p:ℝ)^2) + A.card)*C := by
      rw [← sum_mul, sum_add_distrib, mul_sum]
      simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_eq_mul_one_div (2*(N:ℝ)) (P:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) hcard) hC

theorem finiteCofactorSum_le (J : ℕ) (A : Finset ℕ) (g : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hA : A ⊆ Icc 2 J) (hg : ∀ j ∈ A, g j ≤ C) :
    (∑ j ∈ A, g j) ≤ (J:ℝ)*C := by
  have hc := card_le_card hA
  rw [Nat.card_Icc] at hc
  calc
    _ ≤ ∑ _j ∈ A, C := sum_le_sum hg
    _ = (A.card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hC

end LegendreP2.Proofs.G24
