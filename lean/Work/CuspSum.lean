import CuspCells

namespace ClosedCusp
open Set Real Finset
open scoped BigOperators
noncomputable section

def continuousMass (c B : ℝ) := 16/3 * B^(1/4:ℝ) - 16/5 * c^(1/4:ℝ)
def top (c B : ℝ) := continuousMass c B + (3/4*c^(-(7/4):ℝ) + B^(-(7/4):ℝ))/8

theorem val_nonnegative {c B x : ℝ} (hc : 0 < c) (hb : 0 ≤ B) (hx : 0 ≤ x) :
    0 ≤ val c B x := by
  unfold val selected
  split_ifs <;> simp [Arc.val,lowArc,midArc,tailArc] <;> positivity

theorem large_budget {c B x : ℝ} (hx : 0 < x) (hb : 0 < B) (bx : B < x) :
    budget c B x ≤ top c B := by
  unfold budget selected
  rw [ite_eq_right bx.not_ge]
  norm_num [Arc.budget,Arc.F,Arc.H,Arc.d,tailArc,top,continuousMass]
  have t := Real.rpow_pos_of_pos hx (-(3/4):ℝ)
  have s := Real.rpow_pos_of_pos hx (-(11/4):ℝ)
  nlinarith [mul_pos t hb,mul_pos s hb]

/-- The deficit of the first unit interval pays for the total positive curvature. -/
theorem first_interval {c B : ℝ} (hc : 0 < c) (cb : c ≤ B) :
    top c B - budget c B 1 + val c B 1/2 ≤ continuousMass c B := by
  have hb := hc.trans_le cb
  unfold top budget val selected
  by_cases hB : 1 ≤ B
  · rw [ite_eq_left hB]
    by_cases hC : 1 ≤ c
    · rw [ite_eq_left hC]
      have hb7 := Real.rpow_le_rpow_of_nonpos hc cb (show (-(7/4):ℝ) ≤ 0 by norm_num)
      have h7 := Real.rpow_le_rpow_of_exponent_le hC (show (-(7/4):ℝ) ≤ -1 by norm_num)
      rw [Real.rpow_neg_one] at h7
      norm_num [Arc.budget,Arc.F,Arc.H,Arc.d,Arc.val,lowArc]
      nlinarith [inv_pos.mpr hc]
    · rw [ite_eq_right hC]
      have hc4 := Real.rpow_le_rpow hc.le (le_of_not_ge hC) (show 0 ≤ (1/4:ℝ) by norm_num)
      have h7 := Real.rpow_le_rpow_of_nonpos zero_lt_one hB (show (-(7/4):ℝ) ≤ 0 by norm_num)
      simp only [Real.one_rpow] at hc4 h7
      norm_num [Arc.budget,Arc.F,Arc.H,Arc.d,Arc.val,midArc]
      linarith
  · rw [ite_eq_right hB]
    have hq := Real.rpow_le_rpow hc.le cb (show 0 ≤ (1/4:ℝ) by norm_num)
    have hBq : B ≤ B^(1/4:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hb (le_of_not_ge hB) (show 1/4 ≤ (1:ℝ) by norm_num)
    norm_num [Arc.budget,Arc.F,Arc.H,Arc.d,Arc.val,tailArc,continuousMass]
    nlinarith

theorem partial_trapezoid {c B : ℝ} (hc : 0 < c) (cb : c ≤ B) (n : ℕ) :
    (∑ k ∈ range n, val c B ((k:ℝ)+1)) + val c B ((n:ℝ)+1)/2 ≤
      budget c B ((n:ℝ)+1) - budget c B 1 + val c B 1/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := cell hc cb (j:=(n:ℝ)+1) (by positivity)
    linarith

theorem partial_bound {c B : ℝ} (hc : 0 < c) (cb : c ≤ B) (n : ℕ) :
    ∑ k ∈ range n, val c B ((k:ℝ)+1) ≤ continuousMass c B := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt B
  let N := n + m
  have hN : B < (N : ℝ)+1 := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h0 (k : ℕ) : 0 ≤ val c B ((k:ℝ)+1) := val_nonnegative hc (hc.trans_le cb).le (by positivity)
  have hmono : (∑ k ∈ range n, val c B ((k:ℝ)+1)) ≤ ∑ k ∈ range N, val c B ((k:ℝ)+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right n m)) (fun k _ _ => h0 k)
  have hp := partial_trapezoid hc cb N
  have ht := large_budget (c:=c) (by positivity) (hc.trans_le cb) hN
  linarith [h0 N, first_interval hc cb]

theorem sum_bound {c B : ℝ} (hc : 0 < c) (cb : c ≤ B) :
    (∑' k : ℕ, val c B ((k:ℝ)+1)) ≤ continuousMass c B :=
  Real.tsum_le_of_sum_range_le (fun _ => val_nonnegative hc (hc.trans_le cb).le (by positivity))
    (partial_bound hc cb)

end
end ClosedCusp

