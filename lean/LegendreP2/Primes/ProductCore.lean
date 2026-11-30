import LegendreP2.Inputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! F8, L0b §3 (4). Absolute convergence of the prime correction defining M,
and a telescoping estimate of the tail at an arbitrary strict real cutoff. -/
namespace LegendreP2.Primes

open Finset

/-- Positive correction, extended by zero to nonprimes. -/
noncomputable def primeCorrection (n : ℕ) : ℝ :=
  if n.Prime then -(Real.log (1 - (n : ℝ)⁻¹) + (n : ℝ)⁻¹) else 0

private theorem correction_bounds_real {p : ℝ} (hp : 1 < p) :
    0 ≤ -(Real.log (1 - p⁻¹) + p⁻¹) ∧
    -(Real.log (1 - p⁻¹) + p⁻¹) ≤ 1 / (2 * (p - 1)) - 1 / (2 * p) := by
  have hp0 : 0 < p := by linarith
  have hi : p⁻¹ < 1 := (inv_lt_one₀ hp0).2 hp
  have hy : 0 < 2 * p - 1 := by linarith
  have hy1 : (2 * p - 1)⁻¹ < 1 := (inv_lt_one₀ hy).2 (by linarith)
  constructor
  · linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hi)]
  · have h := Real.log_div_le_sum_range_add (inv_nonneg.mpr hy.le) hy1 0
    simp only [sum_range_zero, Nat.mul_zero, zero_add, pow_one] at h
    have he : (1 + (2 * p - 1)⁻¹) / (1 - (2 * p - 1)⁻¹) = (1 - p⁻¹)⁻¹ := by
      field_simp (disch := first | positivity | linarith)
      ring
    rw [he, Real.log_inv] at h
    have hrs : (2 * p - 1)⁻¹ / (1 - (2 * p - 1)⁻¹ ^ 2) =
        (1 / (2 * (p - 1)) + 1 / (2 * p)) / 2 := by
      have hquad : 0 < p * (p - 1) := mul_pos hp0 (sub_pos.mpr hp)
      field_simp (disch := first | positivity | nlinarith)
      ring
    rw [hrs] at h
    have heq : 1 / (2 * p) = p⁻¹ / 2 := by ring
    rw [heq] at h ⊢
    linarith

theorem primeCorrection_nonneg (n : ℕ) : 0 ≤ primeCorrection n := by
  unfold primeCorrection
  split_ifs with h
  · exact (correction_bounds_real (by exact_mod_cast h.one_lt)).1
  · exact le_rfl

private theorem primeCorrection_le {n : ℕ} (hn : 2 ≤ n) :
    primeCorrection n ≤ 1 / (2 * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ)) := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  unfold primeCorrection
  split_ifs
  · exact (correction_bounds_real h).2
  · apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le <;> linarith

private theorem sum_correction_tail_bound {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∑ i ∈ range k, primeCorrection (i + N) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k : ℝ) + N - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h := primeCorrection_le (n := k + N) (by omega)
    push_cast at h ⊢
    rw [show (k : ℝ) + 1 + N - 1 = k + N by ring]
    linarith

private theorem tsum_correction_tail_bound {N : ℕ} (hN : 2 ≤ N) :
    ∑' i : ℕ, primeCorrection (i + N) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  apply Real.tsum_le_of_sum_range_le (fun i => primeCorrection_nonneg _)
  intro k
  apply (sum_correction_tail_bound hN k).trans
  have h : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  apply sub_le_self
  have : 0 < (k : ℝ) + N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

theorem primeCorrection_summable : Summable primeCorrection := by
  apply (summable_nat_add_iff 2).mp
  apply summable_of_sum_range_le (fun _ => primeCorrection_nonneg _) (c := 1 / 2)
  intro k
  have h := sum_correction_tail_bound (N := 2) (by decide) k
  apply le_trans h
  push_cast
  have : 0 < (k : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (sub_le_self _ (by positivity)).trans_eq (by norm_num)

theorem mertensConstant_summable :
    Summable (fun p : {p : ℕ // Nat.Prime p} =>
      Real.log (1 - ((p.val : ℝ)⁻¹)) + (p.val : ℝ)⁻¹) := by
  have h := (primeCorrection_summable.subtype {p : ℕ | Nat.Prime p}).neg
  apply h.congr
  intro p
  have hp : Nat.Prime p.val := p.property
  change -primeCorrection p.val = _
  simp [primeCorrection, hp]

/-- At an integer cutoff the index starts *at* the integer. -/
noncomputable def primeCorrectionTail (x : ℝ) : ℝ :=
  ∑' i : ℕ, primeCorrection (i + ⌈x⌉₊)

theorem primeCorrectionTail_bounds {x : ℝ} (hx : 1 < x) :
    0 ≤ primeCorrectionTail x ∧ primeCorrectionTail x ≤ 1 / (2 * (x - 1)) := by
  constructor
  · exact tsum_nonneg fun i => primeCorrection_nonneg _
  · have hc := Nat.le_ceil x
    have hc' : (1 : ℝ) < (⌈x⌉₊ : ℝ) := hx.trans_le hc
    have hn : 1 < ⌈x⌉₊ := by exact_mod_cast hc'
    exact (tsum_correction_tail_bound (N := ⌈x⌉₊) (by omega)).trans
      (one_div_le_one_div_of_le (by linarith) (by linarith))

end LegendreP2.Primes
