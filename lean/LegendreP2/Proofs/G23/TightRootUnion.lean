import LegendreP2.Proofs.G23.TightRootSieve

/-! S9 §4, an alternative lower bound for each marked quotient on [46,50].
For primes above the middle cutoff, the union bound charges a second-order
upper sieve on the still-sifted quotient, including repeated prime factors. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton Finset
noncomputable section

private theorem mass_union (n : ℕ) (δ : ℝ) (S : List ℕ) (C : Finset ℕ) (d : ℕ)
    (hd : 0 < d) (hc : ∀ q ∈ C, 0 < q ∧ ∀ r ∈ S, Nat.Coprime r q) :
    divSiftMass n δ S d - ∑ q ∈ C, divSiftMass n δ S (d*q) ≤
      divSiftMass n δ (C.toList ++ S) d := by
  classical
  unfold divSiftMass weightedTotal
  rw [Finset.sum_comm (s := C), ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  simp only [← Finset.mul_sum, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (windowWeight_nonnegative n m δ)
  have hn : ∀ q ∈ C, (0:ℝ) ≤ if divSiftOK S (d*q) m then 1 else 0 := by
    intro q _
    split <;> norm_num
  by_cases hm : divSiftOK S d m
  · by_cases hq : ∃ q ∈ C, q ∣ m/d
    · obtain ⟨q,hqc,hqd⟩ := hq
      have hit := (ok_mul_iff S d q m hd (hc q hqc).1 (hc q hqc).2).mpr ⟨hm,hqd⟩
      have h1 := Finset.single_le_sum hn hqc
      rw [if_pos hit] at h1
      rw [if_pos hm]
      split <;> linarith
    · have good : divSiftOK (C.toList ++ S) d m := by
        refine ⟨hm.1, ?_⟩
        intro q hmem
        rcases List.mem_append.mp hmem with h | h
        · exact fun hq' => hq ⟨q,Finset.mem_toList.mp h,hq'⟩
        · exact hm.2 q h
      rw [if_pos good, if_pos hm]
      linarith only [Finset.sum_nonneg hn]
  · rw [if_neg hm]
    split <;> linarith only [Finset.sum_nonneg hn]

theorem bonUnionBound (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (n : ℕ) (δ : ℝ) (hn : 0 < n) (hδ : 0 < δ ∧ δ ≤ 1/2) (A B : List ℕ)
    (hpr : ∀ p ∈ B ++ A, Nat.Prime p) (hnd : (B ++ A).Nodup)
    (C : Finset ℕ) (hc : ∀ q ∈ C, q.Prime ∧ q ∉ B ++ A)
    (d : ℕ) (hd : 0 < d) :
    ((1-δ)*(2*n)/(d:ℝ)) *
      (((bonMain A B).three - (bonMain A B).two * (∑ q ∈ C, 1/(q:ℚ)) : ℚ) : ℝ) -
      (((bonError A B).three + C.card * (bonError A B).two : ℚ) : ℝ)
      ≤ divSiftMass n δ (C.toList ++ (B ++ A)) d := by
  classical
  have valid := bonBounds residue smooth n δ hn hδ A B hpr hnd
  have low := (valid d hd).2.2.2
  have upper : (∑ q ∈ C, divSiftMass n δ (B ++ A) (d*q)) ≤
      ∑ q ∈ C, (((1-δ)*(2*n)/(d:ℝ) * ((bonMain A B).two:ℝ))*(1/(q:ℝ)) +
        ((bonError A B).two:ℝ)) := by
    apply Finset.sum_le_sum
    intro q hq
    have v := (valid (d*q) (Nat.mul_pos hd (hc q hq).1.pos)).2.2.1
    rw [Nat.cast_mul] at v
    linear_combination v
  have un := mass_union n δ (B ++ A) C d hd (fun q hq => ⟨(hc q hq).1.pos,
    fun r hr => (Nat.coprime_primes (hpr r hr) (hc q hq).1).mpr (fun he => (hc q hq).2 (he ▸ hr))⟩)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at upper
  simp only [Finset.sum_const, nsmul_eq_mul] at upper
  push_cast
  linear_combination low + upper + un

end
end LegendreP2.Proofs.G23
