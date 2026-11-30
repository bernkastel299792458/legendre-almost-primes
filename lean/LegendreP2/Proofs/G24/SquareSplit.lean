import LegendreP2.Proofs.G24.SmallSquares
import LegendreP2.Proofs.G24.LargeSquares

/-! S9 PROOF §6. Assign one square prime to each sifted bad integer.
On the small side charge its quotient wheel. On the large side charge its
cofactor, which occurs at most once in the open window. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset
noncomputable section

private theorem windowWeight_bounds {n m : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ) :
    0 ≤ windowWeight n δ m ∧ windowWeight n δ m ≤ 1 := by
  unfold windowWeight
  split
  · split
    · norm_num
    · rename_i h
      have hpos : 0 < δ * (2 * (n : ℝ)) :=
        mul_pos (lt_of_le_of_ne hδ (Ne.symm h)) (by positivity)
      exact ⟨le_max_left _ _, max_le zero_le_one ((div_le_one hpos).mpr
        (sub_le_iff_le_add.mpr ((min_le_left _ _).trans
          (le_add_of_nonneg_right (le_max_left _ _)))))⟩
  · norm_num

/-- L4. A single square divisor suffices to pay for each bad integer. -/
theorem squareSplit_sound (wheel : type_of% wheelCap_sound)
    (n M T : ℕ) (hn : 1 ≤ n) (hM : 0 < M) (k : Greaves) (hk : k.Valid)
    (hp : ∀ p : ℕ, p ∈ M.primeFactors → (p : ℝ) < k.z) (δ : ℝ) (hd : 0 ≤ δ ∧ δ ≤ 1/2) :
    badTotal n δ k ≤ squareSplitCap n M T k := by
  classical
  let bad (m : ℕ) := ∃ p ∈ primeBand m k.z k.y, p ^ 2 ∣ m
  let rough (m : ℕ) := ∀ q ∈ m.primeFactors, k.z ≤ (q : ℝ)
  let P (m : ℕ) := if h : bad m then h.choose else 0
  let S := (squareWindow n).filter fun m => bad m ∧ rough m
  let cost (m : ℕ) := max 0 (k.w m.minFac)
  have spec {m : ℕ} (hm : m ∈ S) : P m ∈ primeBand m k.z k.y ∧ P m ^ 2 ∣ m := by
    have h := (mem_filter.mp hm).2.1
    simpa only [P, dite_eq_left h] using h.choose_spec
  have hwin {m : ℕ} (hm : m ∈ S) : m ∈ squareWindow n := (mem_filter.mp hm).1
  have hrough {m : ℕ} (hm : m ∈ S) : rough m := (mem_filter.mp hm).2.2
  have major : badTotal n δ k ≤ ∑ m ∈ S, cost m := by
    unfold badTotal weightedTotal
    rw [show (∑ m ∈ S, cost m) = ∑ m ∈ squareWindow n,
        (if bad m ∧ rough m then cost m else 0) from sum_filter ..]
    apply sum_le_sum
    intro m _
    have w := windowWeight_bounds (m := m) hn hd.1
    change _ * (if bad m then (if rough m then 1 else 0) * k.w m.minFac else 0) ≤ _
    by_cases hb : bad m
    · by_cases hr : rough m
      · simp only [hb, hr, ite_true, and_self, one_mul]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) w.1).trans
          (mul_le_of_le_one_left (le_max_left _ _) w.2)
      · simp [hb, hr]
    · simp [hb]
  let A := S.filter fun m => P m ≤ T
  let B := S.filter fun m => ¬ P m ≤ T
  let primes := (Nat.primesLE T).filter fun p : ℕ => k.z ≤ (p : ℝ)
  have map_small (m : ℕ) (hm : m ∈ A) : P m ∈ primes := by
    obtain ⟨hs, ht⟩ := mem_filter.mp hm
    obtain ⟨hf, hz, _⟩ := mem_filter.mp (spec hs).1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ht, Nat.prime_of_mem_primeFactors hf⟩, hz⟩
  have small : ∑ m ∈ A, cost m ≤ ∑ p ∈ primes,
      (wheelCap M ((2*n + p^2 - 1)/p^2) : ℝ) * badPriceAt k p := by
    rw [← sum_fiberwise_of_maps_to map_small cost]
    apply sum_le_sum
    intro p hp'
    let F := A.filter fun m => P m = p
    have hpr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp').1).2
    have incl : F ⊆ (squareWindow n).filter fun m => p ^ 2 ∣ m ∧ m.Coprime M := by
      intro m hm
      obtain ⟨ha, eq⟩ := mem_filter.mp hm
      have hs : m ∈ S := (mem_filter.mp ha).1
      have hw := hwin hs
      have hm0 : m ≠ 0 := by have := (mem_Ioo.mp hw).1; omega
      exact mem_filter.mpr ⟨hw, eq ▸ (spec hs).2,
        coprime_of_sift M m k.z hM hm0 hp (hrough hs)⟩
    have hcard := (card_le_card incl).trans (smallSquare_card wheel n M p hM hpr.pos)
    calc
      ∑ m ∈ F, cost m ≤ ∑ _m ∈ F, badPriceAt k p := by
        apply sum_le_sum
        intro m hm
        obtain ⟨ha, eq⟩ := mem_filter.mp hm
        have hs : m ∈ S := (mem_filter.mp ha).1
        have hpf := (mem_filter.mp (spec hs).1).1
        have hne : m ≠ 1 := by
          intro e
          simp [e] at hpf
        apply max_le (le_max_left _ _)
        exact greavesWeight_le_badPrice k hk hne hpr (eq ▸ Nat.dvd_of_mem_primeFactors hpf)
      _ = (F.card : ℝ) * badPriceAt k p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (le_max_left _ _)
  have large := largeSquare_sum_le n T k hk B P
    (fun _ h => hwin (mem_filter.mp h).1)
    (fun _ h => ⟨lt_of_not_ge (mem_filter.mp h).2, (spec (mem_filter.mp h).1).2⟩)
    (fun _ h => hrough (mem_filter.mp h).1)
  exact major.trans ((sum_filter_add_sum_filter_not S (fun m => P m ≤ T) cost) ▸
    add_le_add small large)

end
end LegendreP2.Proofs.G24
