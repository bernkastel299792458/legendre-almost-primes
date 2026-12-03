import LegendreP2.Skeleton.SieveRosser
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

/-! S8 SMOOTH_PROOF, logarithmic recurrence for smooth moduli.
The logarithm of a factorial bounds the prime mass in each recursion step. -/

noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton Finset

theorem oddPrimeLogMass {z : ℝ} (hz : 2 ≤ z) :
    ∑ p ∈ oddPrimes z, Real.log p / p ≤ Real.log z + 2 := by
  let N := ⌊z⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp {p : ℕ} (h : p ∈ oddPrimes z) : p.Prime ∧ p ≤ N :=
    ⟨(mem_filter.mp h).2.1, Nat.le_floor (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)).le⟩
  have hF {p : ℕ} (h : p ∈ oddPrimes z) :
      (N:ℝ) / (p:ℝ) ≤ (N.factorial.factorization p : ℝ) + 1 := by
    have hfac : N / p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_factorial (hp h).1 (b := Nat.log p N + 2) (by omega)]
      simpa using (single_le_sum (f := fun i => N / p^i) (fun _ _ => Nat.zero_le _) (show
        1 ∈ Ico 1 (Nat.log p N + 2) by simp))
    have hdiv : N < (N / p + 1) * p := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N (hp h).1.pos
    apply (div_le_iff₀ (by exact_mod_cast (hp h).1.pos : (0:ℝ) < p)).mpr
    exact_mod_cast (le_trans hdiv.le (Nat.mul_le_mul_right p (by omega)))
  have hprod : ∑ p ∈ N.factorial.primeFactors,
      (N.factorial.factorization p : ℝ) * Real.log p = Real.log (N.factorial : ℝ) := by
    simp_rw [← Real.log_pow, ← Nat.cast_pow]
    rw [← Real.log_prod (fun p h => by
      exact_mod_cast pow_ne_zero (N.factorial.factorization p) (Nat.prime_of_mem_primeFactors h).ne_zero),
      ← Nat.cast_prod]
    exact congrArg (fun k : ℕ => Real.log k) (Nat.prod_primeFactors_pow_factorization N.factorial_ne_zero).symm
  have hmain : ∑ p ∈ oddPrimes z, (N.factorial.factorization p : ℝ) * Real.log p ≤
      (N:ℝ) * Real.log N := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (fun p h =>
      (hp h).1.mem_primeFactors (Nat.dvd_factorial (hp h).1.pos (hp h).2) N.factorial_ne_zero)
      (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))) _
    rw [hprod, ← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have htheta : ∑ p ∈ oddPrimes z, Real.log p ≤ 2 * (N:ℝ) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (fun p h => Nat.mem_primesLE.mpr
      ⟨(hp h).2,(hp h).1⟩) (fun p _ _ => Real.log_natCast_nonneg p)) _
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    apply (Chebyshev.theta_le_log4_mul_x hNpos.le).trans
    apply mul_le_mul_of_nonneg_right _ hNpos.le
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hsum : (N:ℝ) * (∑ p ∈ oddPrimes z, Real.log p / p) ≤
      (N:ℝ) * Real.log N + 2*N := by
    rw [mul_sum]
    apply le_trans _ (add_le_add hmain htheta)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p h
    calc
      _ = ((N:ℝ)/p) * Real.log p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hF h) (Real.log_natCast_nonneg _)).trans_eq (by ring)
  have hlog := Real.log_le_log hNpos (Nat.floor_le (by linarith : 0 ≤ z))
  calc
    _ ≤ Real.log N + 2 := (le_of_mul_le_mul_left (by linarith only [hsum] :
      (N:ℝ) * _ ≤ (N:ℝ) * (Real.log N + 2)) hNpos)
    _ ≤ _ := by linarith

end LegendreP2.Proofs.H27a
