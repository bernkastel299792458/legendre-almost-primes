import LegendreP2.Primes.Endpoints

/-! F8 / P3. Independent rational comparisons on the endpoints of a closed
real cell cover every prime jump inside it, including both boundaries. -/
namespace LegendreP2.Primes

theorem grid_cell {a b x c A B mLo mHi la lb u : ℝ}
    (ha : 1 < a) (hax : a ≤ x) (hxb : x ≤ b) (hc : 0 ≤ c) (hu : 0 < u)
    (hm₁ : mLo ≤ mertensConstant) (hm₂ : mertensConstant ≤ mHi)
    (hA : A ≤ Hleft a) (hB : primeH b ≤ B)
    (hla : la ≤ Real.log (Real.log a)) (hlb : Real.log (Real.log b) ≤ lb)
    (hub : Real.log b ≤ u)
    (h₁ : -c ≤ (A-lb-mHi)*u^3) (h₂ : (B-la-mLo)*u^3 ≤ c) :
    |Hleft x - Real.log (Real.log x) - mertensConstant| ≤ c / (Real.log x)^3 := by
  classical
  have ha0 := zero_lt_one.trans ha
  have hx0 := ha0.trans_le hax
  have hb0 := hx0.trans_le hxb
  have hs : primesLT a ⊆ primesLT x := by
    intro p hp
    obtain ⟨hp', hp''⟩ := (mem_primesLT_real ha0.le).mp hp
    exact (mem_primesLT_real hx0.le).mpr ⟨hp'.trans_le hax, hp''⟩
  have ht : primesLT x ⊆ primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hp', hp''⟩ := (mem_primesLT_real hx0.le).mp hp
    exact (mem_primesLE_real hb0.le).mpr ⟨hp'.le.trans hxb, hp''⟩
  have he₁ : Hleft a ≤ Hleft x :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have he₂ : Hleft x ≤ primeH b :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
  have ll := Real.log_le_log ha0 hax
  have lr := Real.log_le_log hx0 hxb
  have hxlog := Real.log_pos (ha.trans_le hax)
  have l₁ := Real.log_le_log (Real.log_pos ha) ll
  have l₂ := Real.log_le_log hxlog lr
  have hc₁ := (div_le_iff₀ (pow_pos hu 3)).2 h₁
  rw [neg_div] at hc₁
  have hc₂ := (le_div_iff₀ (pow_pos hu 3)).2 h₂
  have hbgt : c/u^3 ≤ c/(Real.log x)^3 :=
    div_le_div_of_nonneg_left hc (pow_pos hxlog _) (by gcongr; exact lr.trans hub)
  rw [abs_le]
  constructor <;> linarith

end LegendreP2.Primes
