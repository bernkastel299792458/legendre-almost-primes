import LegendreP2.Primes.ProductGamma
import LegendreP2.Interval.Tactic

/-! S7 frozen Rosser main rates. A trapezoidal harmonic lower bound at
2^16 gives the precision for exp(-γ) required by the registered rates. -/

namespace LegendreP2.Proofs.G28
open Filter LegendreP2.Primes
open scoped Topology

private theorem log_ratio_trapezoid {x : ℝ} (hx : 0 < x) :
    Real.log ((x+1)/x) ≤ (1/x+1/(x+1))/2 := by
  let y := 1 / (2*x+1)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y < 1 := by dsimp [y]; rw [div_lt_one (by linarith)]; linarith
  have he : (1+y)/(1-y) = (x+1)/x := by
    dsimp [y]
    field_simp <;> ring
  have ht := Real.log_div_le_sum_range_add hy hy' 0
  rw [he] at ht
  simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.zero_add, pow_one, zero_add] at ht
  have hh : 2*(y/(1-y^2)) = (1/x+1/(x+1))/2 := by
    have hden : 0 < 1-y^2 := by nlinarith [sq_nonneg y, mul_pos (sub_pos.mpr hy') (by linarith : 0 < 1+y)]
    field_simp [hden.ne', hx.ne', (by positivity : 0 < x+1).ne']
    dsimp [y]
    field_simp <;> ring
  linarith only [ht, hh]

private noncomputable def correctedH (n : ℕ) : ℝ := (harmonic n:ℝ) - Real.log n - 1/(2*(n:ℝ))

private theorem corrected_le_gamma (n : ℕ) (hn : 0 < n) :
    correctedH n ≤ Real.eulerMascheroniConstant := by
  have step (k : ℕ) (hk : 0 < k) : correctedH k ≤ correctedH (k+1) := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    have hb := log_ratio_trapezoid hp
    rw [Real.log_div (by positivity) hp.ne'] at hb
    simp only [correctedH, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_add_one, one_div, mul_inv_rev] at *
    linarith only [hb]
  have mono (m : ℕ) (h : n ≤ m) : correctedH n ≤ correctedH m := by
    induction h with
    | refl => rfl
    | step h ih => exact ih.trans (step _ (hn.trans_le h))
  apply ge_of_tendsto Real.tendsto_harmonic_sub_log
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (mono m hm).trans (sub_le_self _ (by positivity))

private theorem grid_lower (q a k : ℕ) :
    (harmonicGrid q a k : ℝ) ≤ (q : ℝ)*((harmonic (a+2^k):ℝ) - (harmonic a:ℝ)) := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, harmonicGrid, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, add_sub_cancel_left, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (a+1:ℕ))).mpr
    exact_mod_cast Nat.div_mul_le_self q (a+1)
  | succ k ih =>
    have l := ih a
    have r := ih (a+2^k)
    rw [show a+2^(k+1) = a+2^k+2^k by rw [pow_succ]; omega]
    simp only [harmonicGrid, Nat.cast_add]
    linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem harmonic_65536 : harmonicGrid (2^80) 0 16 = 14105236518086089223413627 := by
  decide +kernel

theorem exp_neg_gamma_odd : Real.exp (-Real.eulerMascheroniConstant) ≤ 56145948358/10^11 := by
  have grid := grid_lower (2^80) 0 16
  rw [harmonic_65536] at grid
  norm_num only [Nat.reducePow, Nat.zero_add, harmonic_zero, Rat.cast_zero, sub_zero,
    Nat.cast_ofNat] at grid
  have loghi := (scaledLogBounds_correct 16 18 1 (by norm_num)).2
  norm_num only [Rat.cast_one, mul_one, Nat.reducePow, Nat.cast_ofNat,
    Nat.reduceAdd, Nat.cast_one, Nat.cast_pow] at loghi
  have num : (57721566488/10^11:ℚ) + (scaledLogBounds 16 18 1).2 + 1/(2*65536) ≤
      14105236518086089223413627 / 2^80 := by decide +kernel
  have num' := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at num'
  have he := corrected_le_gamma 65536 (by decide)
  unfold correctedH at he
  push_cast at he
  have hg : (57721566488/10^11:ℝ) ≤ Real.eulerMascheroniConstant := by
    linarith only [grid, loghi, num', he]
  apply (Real.exp_le_exp.mpr (neg_le_neg hg)).trans
  apply le_of_lt
  interval_cert 72 24

#print axioms exp_neg_gamma_odd

end LegendreP2.Proofs.G28
