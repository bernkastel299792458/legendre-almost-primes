import Mertens.GammaRefined
namespace DusartWork
open LegendreP2.Primes Real
theorem harmonicGrid_bounds (q a k : ℕ) :
    (harmonicGrid q a k : ℝ) ≤ (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ∧
    (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ≤ harmonicGrid q a k + (2:ℝ)^k := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, harmonicGrid, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, add_sub_cancel_left, ← div_eq_mul_inv]
    have hd : (0 : ℝ) < (a+1:ℕ) := by positivity
    constructor
    · apply (le_div_iff₀ hd).mpr
      exact_mod_cast Nat.div_mul_le_self q (a+1)
    · apply (div_le_iff₀ hd).mpr
      have hm := Nat.mod_lt q (by omega : 0 < a+1)
      have he := Nat.div_add_mod q (a+1)
      have hnat : q ≤ (q/(a+1) + 1)*(a+1) := by
        rw [add_mul, one_mul, Nat.mul_comm (q/(a+1))]
        omega
      exact_mod_cast hnat
  | succ k ih =>
    obtain ⟨hl₁,hu₁⟩ := ih a
    obtain ⟨hl₂,hu₂⟩ := ih (a+2^k)
    rw [show a + 2^(k+1) = (a+2^k)+2^k by rw [pow_succ]; omega]
    simp only [harmonicGrid, Nat.cast_add, pow_succ]
    constructor <;> linarith


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem gammaNumerical :
    (5772156648:ℝ)/10000000000 ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ (5772156653:ℝ)/10000000000 := by
  have grid := harmonicGrid_bounds 1152921504606846976 0 15
  rw [show harmonicGrid 1152921504606846976 0 15 = 12652666299834956457 by decide +kernel] at grid
  norm_num only [Nat.reducePow, Nat.zero_add, harmonic_zero, Rat.cast_zero, sub_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul] at grid
  have ga := gamma_interval 32767
  simp only [low, high, Nat.reduceAdd, Nat.cast_ofNat,
    show (32767:ℝ)+1=32768 by norm_num, show (32767:ℝ)+2=32769 by norm_num] at ga
  have logs : (10397207708399:ℝ)/1000000000000 < log 32768 ∧
      log 32768 < (10397207708400:ℝ)/1000000000000 := by
    constructor <;> interval_cert 50 18
  constructor
  · linarith only [ga.1,grid.1,logs.2]
  · linarith only [ga.2,grid.2,logs.1]
#print axioms gammaNumerical
end DusartWork
