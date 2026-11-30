import LegendreP2.Proofs.G11.GridCertificate

/-! R4, R1 §定点格和整个无穷尾. The 64-column-per-unit certificate uses an odd
and an even majorant from layer four onwards. Each row carries an integer
upper bound for its suffix sums. The second step of each pair multiplies
the row by a rational factor. All comparisons use the largest allowed K. -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G11

private theorem suffix_bound (v t : ℕ → ℕ)
    (h : ∀ j, j < 4224 → v j + t (j+1) ≤ t j) (k m : ℕ) (he : k+m ≤ 4224) :
    ∑ i ∈ range m, v (k+i) ≤ t k := by
  suffices (∑ i ∈ range m, v (k+i)) + t (k+m) ≤ t k by omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have ih' := ih (by omega)
    have h' := h (k+m) (by omega)
    rw [show k+(m+1) = (k+m)+1 by omega]
    omega

private theorem direct_scaled (K w : ℝ) (n j rn rd : ℕ) (v t dst : ℕ → ℕ)
    (hK : 1 ≤ K ∧ K ≤ 1.00027) (hw : 0 ≤ w) (hn : n < 64)
    (hj : 64 ≤ j) (he : j < (n+3)*64) (hd : 0 < rd)
    (ht : ∀ j, j < 4224 → v j + t (j+1) ≤ t j)
    (h : rd * (27*j*v (j-64) + 100027*t (j-64)) ≤ rn*100000*j*dst j) :
    gridDirectPrice 64 n j K (fun _ i => w * (v i : ℝ)) ≤
      (w * (rn : ℝ) / rd) * dst j := by
  let k := j-64
  let m := (n+3)*64-j
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hd' : (0 : ℝ) < rd := by exact_mod_cast hd
  have hs : ∑ i ∈ range m, (v (k+i) : ℝ) ≤ t k := by
    exact_mod_cast suffix_bound v t ht k m (by dsimp [k, m]; omega)
  have hcast : (rd : ℝ) * (27*j*(v k : ℝ) + 100027*(t k : ℝ)) ≤
      (rn : ℝ)*100000*j*dst j := by exact_mod_cast h
  have hcost : (1.00027-1)*(v k : ℝ) + 1.00027/j*(t k : ℝ) ≤
      ((rn : ℝ)/rd)*dst j := by
    field_simp
    nlinarith only [hcast]
  calc
    _ = w * ((K-1)*(v k : ℝ) + K/j * ∑ i ∈ range m, (v (k+i) : ℝ)) := by
      simp only [gridDirectPrice, gridPoint, ← mul_sum, m, k]
      push_cast
      ring
    _ ≤ w * ((1.00027-1)*(v k : ℝ) + 1.00027/j*(t k : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hK.2 _) (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left hs (div_nonneg (by linarith [hK.1]) hj'.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK.2 hj'.le) (Nat.cast_nonneg _))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcost hw).trans_eq (by ring)

/-- The local integer comparisons certify the entire recurrence at once for
any allowed K. 'weight' includes the reciprocal common fixed-point scale. -/
theorem compact_grid_checks (K : ℝ) (hK : 1 ≤ K ∧ K ≤ 1.00027)
    (v t : ℕ → ℕ → ℕ) (weight : ℕ → ℝ) (rn rd : ℕ → ℕ)
    (hw : ∀ n, 0 ≤ weight n) (hw1 : weight 1 = 1 / 2^320)
    (hr : ∀ n, 1 ≤ n → n < 64 →
      0 < rd n ∧ weight (n+1) = weight n * (rn n : ℝ) / rd n)
    (ht : ∀ n j, j < 4224 → v n j + t n (j+1) ≤ t n j)
    (h1 : ∀ j, 64 ≤ j → j < 192 → 3*100027*64*2^320 ≤ (v 1 j + 2^320)*100000*j)
    (hd : ∀ n, 1 ≤ n → n < 64 → ∀ j, (if Odd (n+1) then 192 else 128) ≤ j →
      j < (n+3)*64 → rd n * (27*j*v n (j-64) + 100027*t n (j-64)) ≤ rn n*100000*j*v (n+1) j)
    (ho : ∀ n, 1 ≤ n → n < 64 → Odd (n+1) → ∀ j, 64 ≤ j → j < 192 →
      3*100027*64*v (n+1) 192 ≤ 100000*j*v (n+1) j) :
    RosserGridChecks ℝ 64 64 K (fun n j => weight n * (v n j : ℝ)) := by
  constructor
  · exact fun n j => mul_nonneg (hw n) (Nat.cast_nonneg _)
  · intro j hj he
    have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have h : 3*100027*64*(2:ℝ)^320 ≤ ((v 1 j : ℝ)+2^320)*100000*j := by
      exact_mod_cast h1 j hj he
    rw [hw1]
    unfold gridPoint
    push_cast
    field_simp
    linear_combination (norm := ring_nf) (1/100000)*h + (3*64*(2:ℝ)^320)*hK.2
    rfl
  · intro n hn hl j hj he
    obtain ⟨hdpos, hstep⟩ := hr n hn hl
    rw [hstep]
    exact direct_scaled K (weight n) n j (rn n) (rd n) (v n) (t n) (v (n+1))
      hK (hw n) hl (by split at hj <;> omega) he hdpos (ht n) (hd n hn hl j hj he)
  · intro n hn hl hp j hj he
    have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have h : 3*100027*64*(v (n+1) 192 : ℝ) ≤ 100000*j*(v (n+1) j : ℝ) := by
      exact_mod_cast ho n hn hl hp j hj he
    have hK' := mul_le_mul_of_nonneg_right hK.2 (Nat.cast_nonneg (α := ℝ) (v (n+1) 192))
    have hratio : 3*K / gridPoint 64 j * (v (n+1) 192 : ℝ) ≤ v (n+1) j := by
      unfold gridPoint
      push_cast
      field_simp
      nlinarith only [h, hK']
    convert mul_le_mul_of_nonneg_left hratio (hw (n+1)) using 1 <;> ring

end LegendreP2.Proofs.G11
