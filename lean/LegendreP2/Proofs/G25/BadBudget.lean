import LegendreP2.Proofs.G25.BadWheel
import LegendreP2.Proofs.G25.BadPrimeTail

/-! S9 §6. Bound the two actual sums in the square-splitting receipt using
a fixed wheel and cutoff. All per-prime roundoff is paid in the linear term. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem wheel_price (n p : ℕ) (hp : 0 < p) :
    (wheelCap 30 ((2*n+p^2-1)/p^2) : ℝ) ≤ (8/30:ℝ)*(2*(n:ℝ))/(p:ℝ)^2 + 31 := by
  let B := (2*n+p^2-1)/p^2
  have hw := Nat.cast_le (α := ℝ) |>.2 (wheelCap_thirty B)
  have hper : ((B/30:ℕ):ℝ)*30 ≤ B := by exact_mod_cast Nat.div_mul_le_self B 30
  have hquot : B*p^2 ≤ 2*n+p^2 := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hB : (B:ℝ)*(p:ℝ)^2 ≤ 2*n+(p:ℝ)^2 := by exact_mod_cast hquot
  push_cast at hw
  apply hw.trans
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hp))]
  nlinarith [mul_le_mul_of_nonneg_right hper (sq_nonneg (p:ℝ))]

private theorem price_sum (S : Finset ℕ) (f : ℕ → ℝ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∀ p ∈ S, 110 < p ∧ p.Prime)
    (hsmall : ∀ p ∈ S, p ≤ 1000 → f p ≤ x)
    (hmid : ∀ p ∈ S, p ≤ 20000 → f p ≤ y)
    (hmax : ∀ p ∈ S, f p ≤ 1) :
    (∑ p ∈ S, f p / (p:ℝ)^2) ≤ x*(133/100000) + y/1998 + 1/39998 := by
  classical
  let A := S.filter (· ≤ 1000)
  let B := (S.filter (fun p => ¬p ≤ 1000)).filter (· ≤ 20000)
  let C := (S.filter (fun p => ¬p ≤ 1000)).filter (fun p => ¬p ≤ 20000)
  have split_sum : (∑ p ∈ S, f p/(p:ℝ)^2) =
      (∑ p ∈ A, f p/(p:ℝ)^2) + (∑ p ∈ B, f p/(p:ℝ)^2) + ∑ p ∈ C, f p/(p:ℝ)^2 := by
    dsimp only [A,B,C]
    rw [add_assoc, sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  rw [split_sum]
  have scale (s : Finset ℕ) (c C : ℝ) (hc : 0 ≤ c)
      (hf : ∀ p ∈ s, f p ≤ c) (hC : (∑ p ∈ s, 1/(p:ℝ)^2) ≤ C) :
      (∑ p ∈ s, f p/(p:ℝ)^2) ≤ c*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hC hc)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (hf p hp) (sq_nonneg (p:ℝ))
  have hA := scale A x (133/100000) hx
    (fun p h => hsmall p (mem_filter.mp h).1 (mem_filter.mp h).2)
    (small_prime_square_sum A (fun p h => ⟨(hs p (mem_filter.mp h).1).1,
      (mem_filter.mp h).2, (hs p (mem_filter.mp h).1).2⟩))
  have oddP (p) (hp : p ∈ S) : Odd p :=
    (hs p hp).2.odd_of_ne_two (by have := (hs p hp).1; omega)
  have hB := scale B y (1/(2*999)) hy
    (fun p h => hmid p (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    (odd_prime_square_tail B 999 (by decide) (by
      intro p hp
      obtain ⟨h,_⟩ := mem_filter.mp hp
      obtain ⟨hin,hlo⟩ := mem_filter.mp h
      exact ⟨by omega, oddP p hin⟩))
  have hC := scale C 1 (1/(2*19999)) (by norm_num)
    (fun p h => hmax p (mem_filter.mp (mem_filter.mp h).1).1)
    (odd_prime_square_tail C 19999 (by decide) (by
      intro p hp
      obtain ⟨h,hlo⟩ := mem_filter.mp hp
      exact ⟨by omega, oddP p (mem_filter.mp h).1⟩))
  linarith only [hA,hB,hC]

theorem squareSplit_thirty_prices (n T : ℕ) (k : Greaves) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 110 < k.z)
    (hsmall : ∀ p : ℕ, p ≤ 1000 → badPriceAt k p ≤ x)
    (hmid : ∀ p : ℕ, p ≤ 20000 → badPriceAt k p ≤ y)
    (hmax : ∀ p : ℕ, badPriceAt k p ≤ 1) :
    squareSplitCap n 30 T k ≤
      (8/30:ℝ)*(2*(n:ℝ))*(x*(133/100000) + y/1998 + 1/39998) +
        31*((T+1:ℕ):ℝ) + (((n^2+2*n)/(T+1)^2 : ℕ) : ℝ) := by
  classical
  let S := (Nat.primesLE T).filter (fun p:ℕ => k.z ≤ (p:ℝ))
  let J := (Icc 2 ((n^2+2*n)/(T+1)^2)).filter (fun j:ℕ => k.z ≤ (j.minFac:ℝ))
  have hprime (p : ℕ) (h : p ∈ S) : 110 < p ∧ p.Prime := by
    obtain ⟨hp,hp'⟩ := mem_filter.mp h
    exact ⟨by exact_mod_cast hz.trans_le hp', Nat.prime_of_mem_primesLE hp⟩
  have hs := price_sum S (badPriceAt k) x y hx hy hprime (fun p _ => hsmall p)
    (fun p _ => hmid p) (fun p _ => hmax p)
  have hScard : S.card ≤ T+1 := by
    apply le_trans (card_le_card (t := range (T+1)) ?_) (card_range _).le
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE (mem_filter.mp hp).1))
  have hJcard : J.card ≤ (n^2+2*n)/(T+1)^2 := by
    have bound (u : ℕ) : (Icc 2 u).card ≤ u := by rw [Nat.card_Icc]; omega
    exact (card_filter_le ..).trans (bound _)
  unfold squareSplitCap
  change (∑ p ∈ S, _ ) + (∑ j ∈ J, _) ≤ _
  apply add_le_add
  · calc
      _ ≤ ∑ p ∈ S, ((8/30:ℝ)*(2*(n:ℝ))*(badPriceAt k p/(p:ℝ)^2) + 31) := by
        apply sum_le_sum
        intro p hp
        have hw := mul_le_mul_of_nonneg_right (wheel_price n p (hprime p hp).2.pos)
          (le_max_left 0 _ : 0 ≤ badPriceAt k p)
        rw [add_mul] at hw
        apply hw.trans
        rw [div_mul_eq_mul_div, mul_div_assoc]
        apply add_le_add (le_refl _)
        simpa only [badPriceAt, mul_one] using
          mul_le_mul_of_nonneg_left (hmax p) (by norm_num : (0:ℝ) ≤ 31)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
          (by have h : (S.card:ℝ) ≤ (T+1:ℕ) := by exact_mod_cast hScard
              linarith)
  · calc
      _ ≤ ∑ _j ∈ J, (1:ℝ) := sum_le_sum (fun j _ => hmax j.minFac)
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hJcard

theorem squareSplit_thirty (n T : ℕ) (k : Greaves) (hz : 110 < k.z)
    (hsmall : ∀ p : ℕ, p ≤ 1000 → badPriceAt k p ≤ 7/54)
    (hmid : ∀ p : ℕ, p ≤ 20000 → badPriceAt k p ≤ 10/54)
    (hmax : ∀ p : ℕ, badPriceAt k p ≤ 1) :
    squareSplitCap n 30 T k ≤
      (8/30:ℝ)*(2*(n:ℝ))*((7/54)*(133/100000) + (10/54)/1998 + 1/39998) +
        31*((T+1:ℕ):ℝ) + (((n^2+2*n)/(T+1)^2 : ℕ) : ℝ) :=
  squareSplit_thirty_prices n T k _ _ (by norm_num) (by norm_num) hz hsmall hmid hmax

end
end LegendreP2.Proofs.G25
