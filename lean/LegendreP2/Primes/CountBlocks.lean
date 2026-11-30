import LegendreP2.Primes.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! F8/P1, finite leaves of blueprint §3. A slab counts every prime once.
Bounds for log at each slab entrance use integer powers with denominator 64. -/
namespace LegendreP2.Primes

open Real Finset

def countBlock (mask k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => countBlock mask k i + if blockPrime 256 mask (k+i+1) then 1 else 0

private lemma primeCount_next (k : ℕ) :
    Nat.primeCounting (k+1) = Nat.primeCounting k + if (k+1).Prime then 1 else 0 :=
  Nat.count_succ ..

private lemma theta_next (k : ℕ) : Chebyshev.theta ((k+1 : ℕ) : ℝ) =
    Chebyshev.theta k + if (k+1).Prime then log ((k+1 : ℕ) : ℝ) else 0 := by
  simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter,
    sum_Ioc_succ_top (Nat.zero_le k)]

private lemma countBlock_sound {k len : ℕ} (h : k + len ≤ 65536) :
    Nat.primeCounting (k+len) = Nat.primeCounting k + countBlock (divisorMask 256) k len ∧
    Chebyshev.theta (k:ℝ) + (countBlock (divisorMask 256) k len : ℝ) * log ((k+1:ℕ):ℝ) ≤
      Chebyshev.theta ((k+len:ℕ):ℝ) := by
  induction len with
  | zero => simp [countBlock]
  | succ len ih =>
    obtain ⟨hc, ht⟩ := ih (by omega)
    have hp := blockPrime_correct (b := 256) (n := k+len+1) (by decide) (by omega)
    rw [Nat.add_succ, primeCount_next, theta_next, countBlock, hc]
    by_cases hq : (k+len+1).Prime
    · simp only [ite_eq_left (hp.mpr hq), ite_eq_left hq]
      have hl : log ((k+1:ℕ):ℝ) ≤ log ((k+len+1:ℕ):ℝ) :=
        log_le_log (by positivity) (by exact_mod_cast (show k+1 ≤ k+len+1 by omega))
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_add_one]
      linarith only [ht, hl]
    · simp only [ite_eq_right (fun h' ↦ hq (hp.mp h')), ite_eq_right hq, Nat.add_zero,
        add_zero, true_and, eq_self]
      exact ht

structure CountPrefix (k c s : ℕ) : Prop where
  count : Nat.primeCounting k = c
  theta : (s:ℝ) * log 2 / 64 ≤ Chebyshev.theta k
  small : ∀ n : ℕ, 3 ≤ n → n ≤ k →
    (Nat.primeCounting n:ℝ) * log n < (63/50) * n

theorem countPrefix_start : CountPrefix 2 1 0 where
  count := by decide
  theta := by simpa using Chebyshev.theta_nonneg 2
  small := by omega

theorem countPrefix_step {k b c s d l : ℕ} (prev : CountPrefix k c s)
    (hk : 2 ≤ k) (hb : k ≤ b) (hB : b ≤ 65536)
    (hc : countBlock (divisorMask 256) k (b-k) = d)
    (hlo : 2^l ≤ (k+1)^64) (hhi : (k+1)^64 < 2^(l+1))
    (hs : (c+d)*(l+1)*693148*50 < 63*1000000*64*(k+1)) :
    CountPrefix b (c+d) (s+d*l) := by
  have he := countBlock_sound (k := k) (len := b-k) (by omega)
  rw [Nat.add_sub_of_le hb, hc, prev.count] at he
  have hL : (l:ℝ) * log 2 ≤ 64 * log ((k+1:ℕ):ℝ) := by
    have h' : (2:ℝ)^l ≤ (((k+1:ℕ):ℝ))^64 := by exact_mod_cast hlo
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h'
  have hU : 64 * log ((k+1:ℕ):ℝ) < ((l:ℝ)+1) * log 2 := by
    have h' : (((k+1:ℕ):ℝ))^64 < (2:ℝ)^(l+1) := by exact_mod_cast hhi
    simpa only [log_pow, Nat.cast_ofNat, Nat.cast_add_one] using log_lt_log (by positivity) h'
  refine ⟨he.1, ?_, ?_⟩
  · push_cast
    linarith only [prev.theta, he.2, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) d)]
  · intro n hn hn'
    by_cases hnk : n ≤ k
    · exact prev.small n hn hnk
    have hkn : k+1 ≤ n := by omega
    have hmono := log_div_self_antitoneOn (show ((k+1:ℕ):ℝ) ∈ Set.Ici (exp 1) by
      exact exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ k+1 by omega)))
      (show (n:ℝ) ∈ Set.Ici (exp 1) by exact exp_one_lt_three.le.trans (by exact_mod_cast hn))
      (by exact_mod_cast hkn)
    change log n / n ≤ log ((k+1:ℕ):ℝ) / ((k+1:ℕ):ℝ) at hmono
    have hC : (Nat.primeCounting n:ℝ) ≤ (c+d:ℕ) := by
      exact_mod_cast (Nat.monotone_primeCounting hn').trans_eq he.1
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hA : 0 < ((k+1:ℕ):ℝ) := by positivity
    have hlg : 0 ≤ log ((k+1:ℕ):ℝ) := log_natCast_nonneg _
    have htd : (c+d:ℕ) * log ((k+1:ℕ):ℝ) < (63/50) * ((k+1:ℕ):ℝ) := by
      have hs' : ((c+d:ℕ):ℝ)*((l:ℝ)+1)*693148*50 < 63*1000000*64*((k+1:ℕ):ℝ) := by
        exact_mod_cast hs
      have hulg := mul_le_mul_of_nonneg_left log_two_lt_d9.le (show (0:ℝ) ≤ (l:ℝ)+1 by positivity)
      have hlb : 64 * log ((k+1:ℕ):ℝ) ≤ ((l:ℝ)+1) * (693148 / 1000000) := by
        linarith only [hU, hulg, (Nat.cast_nonneg (α:=ℝ) l)]
      linarith only [hs',mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α:=ℝ) (c+d))]
    have hgoal : (Nat.primeCounting n:ℝ) * (log n / n) < 63 / 50 := calc
      _ ≤ (Nat.primeCounting n:ℝ) * (log ((k+1:ℕ):ℝ) / ((k+1:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (c+d:ℕ) * (log ((k+1:ℕ):ℝ) / ((k+1:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
      _ < _ := by rw [← mul_div_assoc, div_lt_iff₀ hA]; exact htd
    rw [← mul_div_assoc, div_lt_iff₀ hp] at hgoal
    exact hgoal

end LegendreP2.Primes
