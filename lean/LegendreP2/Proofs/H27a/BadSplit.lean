import LegendreP2.Proofs.H27a.BadTail
import LegendreP2.Proofs.G24.SquareSplit
import LegendreP2.Proofs.G24.WheelCap
import LegendreP2.Proofs.G25.BadWheel

/-! S8 bad-square column. Sift the quotient by the 30-wheel and apply the
linear logarithmic price on the prime axis. Large square divisors are
charged by their cofactor using the G24 square split. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton Finset
noncomputable section

private theorem wheel_price (n p : ℕ) (hp : 0 < p) :
    (wheelCap 30 ((2*n+p^2-1)/p^2) : ℝ) ≤ (8/30:ℝ)*(2*(n:ℝ))/(p:ℝ)^2 + 31 := by
  let B := (2*n+p^2-1)/p^2
  have hw := Nat.cast_le (α := ℝ) |>.2 (G25.wheelCap_thirty B)
  have hper : ((B/30:ℕ):ℝ)*30 ≤ B := by exact_mod_cast Nat.div_mul_le_self B 30
  have hquot : B*p^2 ≤ 2*n+p^2 := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hB : (B:ℝ)*(p:ℝ)^2 ≤ 2*n+(p:ℝ)^2 := by exact_mod_cast hquot
  push_cast at hw
  apply hw.trans
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hp))]
  nlinarith [mul_le_mul_of_nonneg_right hper (sq_nonneg (p:ℝ))]

private theorem cofactor_budget (n : ℕ) (hn : (10^28:ℝ) ≤ n) :
    let T := n / 10^9
    31*((T+1:ℕ):ℝ) + (((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ (n:ℝ)/10^7 := by
  let T := n / 10^9
  have h : n+1 ≤ 10^9*(T+1) := by dsimp [T]; omega
  have hj : (n^2+2*n)/(T+1)^2 ≤ 10^18 := by
    apply Nat.div_le_of_le_mul
    calc
      _ ≤ (n+1)^2 := by nlinarith
      _ ≤ (10^9*(T+1))^2 := Nat.pow_le_pow_left h 2
      _ = _ := by ring
  have ht : T * 10^9 ≤ n := Nat.div_mul_le_self ..
  have hj' : (((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ 10^18 := by exact_mod_cast hj
  have ht' : (T:ℝ)*10^9 ≤ n := by exact_mod_cast ht
  change 31*((T+1:ℕ):ℝ)+(((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ (n:ℝ)/10^7
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hj',ht',hn]

/-- Bound the original (unnormalized) bad total using two 30-wheels. -/
theorem bad_split (n : ℕ) (δ : ℝ) (k : Greaves) (hk : k.Valid)
    (hn : 1 ≤ n) (hlarge : (10^28:ℝ) ≤ n) (hδ : 0 ≤ δ ∧ δ ≤ 1/2)
    (e A : ℝ) (he : 0 < e) (hell : e ≤ Real.log k.D) (hA : 30 < A)
    (hcut : A+30 ≤ k.z) (hslope : e*k.V+1/2 ≤ Real.log A) :
    badTotal n δ k ≤ (n:ℝ)*(2*(8/30)^2*(Real.log A+1-e*k.V)/(e*A)+1/10^7) := by
  classical
  let T := n / 10^9
  let S := (Nat.primesLE T).filter (fun p:ℕ => k.z ≤ (p:ℝ))
  let J := (Icc 2 ((n^2+2*n)/(T+1)^2)).filter (fun j:ℕ => k.z ≤ (j.minFac:ℝ))
  have hcut' : ∀ p ∈ (30:ℕ).primeFactors, (p:ℝ) < k.z := by
    intro p hp
    have := Nat.le_of_dvd (by decide : 0 < 30) (Nat.dvd_of_mem_primeFactors hp)
    exact (by exact_mod_cast this : (p:ℝ) ≤ 30).trans_lt (by linarith)
  have paid := G24.squareSplit_sound G24.wheelCap_sound n 30 T hn (by decide) k hk hcut' δ hδ
  have spec (p) (hp : p ∈ S) : A+30 ≤ (p:ℝ) ∧ p.Prime :=
    ⟨hcut.trans (mem_filter.mp hp).2, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1⟩
  have hmax (p : ℕ) : badPriceAt k p ≤ 1 := by
    apply max_le zero_le_one ((min_le_left ..).trans ?_)
    change k.U-k.V ≤ 1
    linarith [hk.u_lt,hk.vpos]
  have hprice (p) (hp : p ∈ S) :
      badPriceAt k p ≤ (Real.log p-e*k.V)/e := by
    have hAp : A ≤ (p:ℝ) := by linarith [(spec p hp).1]
    have hlog := Real.log_le_log (by linarith : 0 < A) hAp
    have hpLog := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (spec p hp).2.one_le)
    apply max_le (div_nonneg (by linarith) he.le)
    apply (min_le_right ..).trans
    rw [sub_div, mul_div_cancel_left₀ _ he.ne']
    exact sub_le_sub_right (div_le_div_of_nonneg_left hpLog he hell) _
  have hprime := bad_prime_tail S A (e*k.V) hA hslope spec
  have hSprice : (∑ p ∈ S, badPriceAt k p/(p:ℝ)^2) ≤
      ((8/30)*((Real.log A+1-e*k.V)/A))/e := by
    apply le_trans _ (div_le_div_of_nonneg_right hprime he.le)
    rw [Finset.sum_div]
    apply sum_le_sum
    intro p hp
    exact (div_le_div_of_nonneg_right (hprice p hp) (sq_nonneg _)).trans_eq (by ring)
  have hScard : S.card ≤ T+1 := by
    apply le_trans (card_le_card (t := range (T+1)) ?_) (card_range _).le
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE (mem_filter.mp hp).1))
  have hJcard : J.card ≤ (n^2+2*n)/(T+1)^2 := by
    have bound (u : ℕ) : (Icc 2 u).card ≤ u := by rw [Nat.card_Icc]; omega
    exact (card_filter_le ..).trans (bound _)
  have small : (∑ p ∈ S,
      (wheelCap 30 ((2*n+p^2-1)/p^2):ℝ)*badPriceAt k p) ≤
      (8/30:ℝ)*(2*n)*(((8/30)*((Real.log A+1-e*k.V)/A))/e)+31*((T+1:ℕ):ℝ) := by
    calc
      _ ≤ ∑ p ∈ S, ((8/30:ℝ)*(2*(n:ℝ))*(badPriceAt k p/(p:ℝ)^2)+31) := by
        apply sum_le_sum
        intro p hp
        have hw := mul_le_mul_of_nonneg_right (wheel_price n p (spec p hp).2.pos)
          (le_max_left 0 _ : 0 ≤ badPriceAt k p)
        rw [add_mul] at hw
        apply hw.trans
        rw [div_mul_eq_mul_div, mul_div_assoc]
        apply add_le_add (le_refl _)
        simpa only [badPriceAt, mul_one] using
          mul_le_mul_of_nonneg_left (hmax p) (by norm_num : (0:ℝ) ≤ 31)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hSprice (by positivity))
          (by have h : (S.card:ℝ) ≤ (T+1:ℕ) := by exact_mod_cast hScard
              linarith)
  have big : (∑ j ∈ J, badPriceAt k j.minFac) ≤ (((n^2+2*n)/(T+1)^2:ℕ):ℝ) := by
    calc
      _ ≤ ∑ _j ∈ J, (1:ℝ) := sum_le_sum (fun j _ => hmax j.minFac)
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hJcard
  have h := paid.trans (add_le_add small big)
  have costs := cofactor_budget n hlarge
  change 31*((T+1:ℕ):ℝ)+(((n^2+2*n)/(T+1)^2:ℕ):ℝ) ≤ (n:ℝ)/10^7 at costs
  calc
    _ ≤ (8/30:ℝ)*(2*n)*(((8/30)*((Real.log A+1-e*k.V)/A))/e)+(n:ℝ)/10^7 := by
      linarith only [h,costs]
    _ = _ := by ring

end
end LegendreP2.Proofs.H27a
