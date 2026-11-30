import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic

/-! F8/P1, blueprint §3. Chebyshev's factorial combination and the upper bound
for θ. Two iterations suffice because Mathlib already bounds θ by x log 4. -/
namespace LegendreP2.Primes

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

private noncomputable def logFact (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, log n

private def weight (k : ℕ) : ℤ :=
  k - (↑(k / 2) : ℤ) - ↑(k / 3) - ↑(k / 5) + ↑(k / 30)

private lemma weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 30
    · interval_cases k <;> decide
    have period (m : ℕ) : weight (m+30) = weight m := by
      have hd (a b : ℕ) (ha : 0 < a) (hab : b * a = 30) :
          (m+30) / a = m/a+b := by rw [← hab, Nat.add_mul_div_right _ _ ha]
      unfold weight
      rw [hd 2 15 (by decide) (by decide), hd 3 10 (by decide) (by decide),
        hd 5 6 (by decide) (by decide), hd 30 1 (by decide) (by decide)]
      push_cast
      ring
    have he : weight k = weight (k - 30) := by
      simpa [Nat.sub_add_cancel (show 30 ≤ k by omega)] using period (k-30)
    rw [he]
    exact ih _ (by omega)

private lemma weight_small {k : ℕ} (hl : 1 ≤ k) (hr : k < 6) : weight k = 1 := by
  interval_cases k <;> decide

private lemma logFact_sum {x : ℝ} {N : ℕ} (hn : ⌊x⌋₊ ≤ N) :
    logFact x = ∑ d ∈ Ioc 0 N, (⌊x⌋₊ / d : ℕ) * Λ d := by
  classical
  unfold logFact
  calc
    _ = ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 N, if d ∣ m then Λ d else 0 := by
      apply sum_congr rfl
      intro m hm
      rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      have h := mem_Ioc.mp hm
      constructor
      · rintro ⟨hd, hm'⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd h.1, (Nat.le_of_dvd h.1 hd).trans (h.2.trans hn)⟩, hd⟩
      · exact fun hd ↦ ⟨hd.2, h.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

private noncomputable def comb (x : ℝ) :=
  logFact x - logFact (x / 2) - logFact (x / 3) - logFact (x / 5) + logFact (x / 30)

private lemma logFact_div (x : ℝ) (a : ℕ) :
    logFact (x / a) = ∑ d ∈ Ioc 0 ⌊x⌋₊, ((⌊x⌋₊ / d / a : ℕ) : ℝ) * Λ d := by
  rw [logFact_sum (N := ⌊x⌋₊) (by rw [Nat.floor_div_natCast]; exact Nat.div_le_self ..),
    Nat.floor_div_natCast]
  apply sum_congr rfl
  intro d _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm a d]

private lemma comb_sum (x : ℝ) :
    comb x = ∑ d ∈ Ioc 0 ⌊x⌋₊, (weight (⌊x⌋₊ / d) : ℝ) * Λ d := by
  have hd (n : ℕ) (_hn : 1 ≤ n) := logFact_div x n
  unfold comb
  rw [logFact_sum (N := ⌊x⌋₊) le_rfl]
  norm_num1 at hd ⊢
  rw [show logFact (x / 2) = _ from hd 2 (by decide),
      show logFact (x / 3) = _ from hd 3 (by decide),
      show logFact (x / 5) = _ from hd 5 (by decide),
      show logFact (x / 30) = _ from hd 30 (by decide)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [weight, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma theta_step (x : ℝ) :
    Chebyshev.theta x - Chebyshev.theta (x / 6) ≤ comb x := by
  classical
  let n := ⌊x⌋₊
  have he : ⌊x / 6⌋₊ = n / 6 := Nat.floor_div_natCast x 6
  have hs : Chebyshev.theta x - Chebyshev.theta (x / 6) =
      ∑ p ∈ (Ioc (n / 6) n).filter Nat.Prime, log p := by
    simp only [Chebyshev.theta, he, sum_filter]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm, sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self n 6)]
  rw [hs, comb_sum]
  calc
    _ = ∑ p ∈ (Ioc (n / 6) n).filter Nat.Prime, (weight (n / p) : ℝ) * Λ p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨h, hprime⟩ := mem_filter.mp hp
      obtain ⟨hl, hr⟩ := mem_Ioc.mp h
      have h₁ : 1 ≤ n / p := (Nat.le_div_iff_mul_le hprime.pos).2 (by simpa)
      have h₂ : n / p < 6 := (Nat.div_lt_iff_lt_mul hprime.pos).2 (by
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).1 hl)
      simp [weight_small h₁ h₂, ArithmeticFunction.vonMangoldt_apply_prime hprime]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter, mem_Ioc] at hp ⊢
        exact ⟨hp.2.pos, hp.1.2⟩
      · intro p _ _
        exact mul_nonneg (by exact_mod_cast weight_nonneg (n / p)) ArithmeticFunction.vonMangoldt_nonneg

private lemma comb_le {x : ℝ} (hx : 30 ≤ x) :
    comb x ≤ (923/1000) * x + 5 * (1 + log x) := by
  have hm (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 30) :
      logFact (x / a) ≤ (x / a) * (log x - log a) - x / a + log x + 1 ∧
      (x / a) * (log x - log a) - x / a - log x + 1 ≤ logFact (x / a) := by
    have hap : 0 < a := by linarith
    have hy : 1 ≤ x / a := (le_div_iff₀ hap).2 (by linarith)
    have hle : log (x / a) ≤ log x := log_le_log (by linarith) (div_le_self (by linarith) ha)
    have hu := sum_log_le hy
    have hl := le_sum_log hy
    change logFact _ ≤ _ at hu
    change _ ≤ logFact _ at hl
    rw [log_div (by linarith) hap.ne'] at hu hl hle
    constructor <;> linarith
  have h1 := (hm 1 (by norm_num) (by norm_num)).1
  simp only [div_one, log_one, sub_zero] at h1
  have h2 := (hm 2 (by norm_num) (by norm_num)).2
  have h3 := (hm 3 (by norm_num) (by norm_num)).2
  have h5 := (hm 5 (by norm_num) (by norm_num)).2
  have h30 := (hm 30 (by norm_num) (by norm_num)).1
  have h30log : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  rw [h30log] at h30
  have hcoeff : (14 * log 2 + 9 * log 3 + 5 * log 5) / 30 ≤ 923 / 1000 := by
    linarith only [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]
  have hprod := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ x by linarith)
  unfold comb
  linarith only [h1,h2,h3,h5,h30,hprod]

/-- Elementary factorial estimate from blueprint §3, P1. -/
theorem thetaUpper {x : ℝ} (hx : 65536 ≤ x) : Chebyshev.theta x ≤ (28/25) * x := by
  have h₁ := (theta_step x).trans (comb_le (by linarith : 30 ≤ x))
  have h₂ := (theta_step (x/6)).trans (comb_le (by linarith : 30 ≤ x/6))
  have h₃ := Chebyshev.theta_le_log4_mul_x (x := x/6/6) (by linarith)
  have h₄ : log (x/6) ≤ log x := log_le_log (by linarith) (by linarith)
  have hl : log (65536 : ℝ) = 16 * log 2 := by
    rw [show (65536 : ℝ) = 2^16 by norm_num, log_pow]; norm_num
  have hmono := log_div_self_antitoneOn (show (65536 : ℝ) ∈ Set.Ici (exp 1) by
    exact (exp_one_lt_three.le.trans (by norm_num))) (show x ∈ Set.Ici (exp 1) by
    exact (exp_one_lt_three.le.trans (by linarith))) hx
  change log x / x ≤ log 65536 / 65536 at hmono
  have hlog : log x ≤ x / 5500 := by
    have hs : log x / x ≤ 1 / 5500 := hmono.trans (by rw [hl]; linarith only [log_two_lt_d9])
    have := (div_le_iff₀ (show 0 < x by linarith)).1 hs
    linarith
  rw [log_four_eq] at h₃
  have hu := mul_le_mul_of_nonneg_right log_two_lt_d9.le (show 0 ≤ x by linarith)
  linarith only [h₁,h₂,h₃,h₄,hlog,hu,hx]

end LegendreP2.Primes
