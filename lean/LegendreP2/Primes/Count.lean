import LegendreP2.Primes.CountRay
import LegendreP2.Primes.CountData

/-! F8/P1. Assemble the certified finite prefix and the elementary factorial ray. -/
namespace LegendreP2.Primes

open Real

/-- Exact P1 prime-count estimate, independent of Dusart. -/
theorem primeCountUpper : countUpper := by
  have p := countPrefix65536
  apply countUpper_of_finite
  · intro x hx hx'
    have hl := log_pos hx
    have hp : 0 < x := by linarith
    rw [lt_div_iff₀ hl]
    by_cases hsmall : ⌊x⌋₊ ≤ 2
    · have hc : Nat.primeCounting ⌊x⌋₊ ≤ 1 :=
        (Nat.monotone_primeCounting hsmall).trans_eq countPrefix_start.count
      have hc' : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_right hc' hl.le
      linarith [log_le_sub_one_of_pos hp]
    let n := ⌊x⌋₊
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hf : (n:ℝ) ≤ x := Nat.floor_le hp.le
    have he : n ≤ 65536 := by exact_mod_cast (show (n:ℝ) ≤ 65536 by linarith)
    have hb := p.small n hn he
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmono := log_div_self_antitoneOn (show (n:ℝ) ∈ Set.Ici (exp 1) by
      exact exp_one_lt_three.le.trans (by exact_mod_cast hn))
      (show x ∈ Set.Ici (exp 1) by
        exact (exp_one_lt_three.le.trans (by exact_mod_cast hn)).trans hf) hf
    have hfrac : (Nat.primeCounting n:ℝ) * log x / x < 63/50 := calc
      _ = (Nat.primeCounting n:ℝ) * (log x / x) := by ring
      _ ≤ (Nat.primeCounting n:ℝ) * (log n / n) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ < _ := by rwa [← mul_div_assoc, div_lt_iff₀ hn']
    exact (div_lt_iff₀ hp).1 hfrac
  · rw [p.count]
    have hlog : log (65536:ℝ) = 16 * log 2 := by
      rw [show (65536:ℝ) = 2^16 by norm_num,log_pow]; norm_num
    have ht := p.theta
    norm_num1 at ht ⊢
    have hpos := log_pos (by norm_num : (1:ℝ) < 65536)
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos, hlog]
    linarith only [ht,log_two_lt_d9,log_two_gt_d9]

end LegendreP2.Primes
