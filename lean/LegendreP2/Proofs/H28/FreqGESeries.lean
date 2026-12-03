import LegendreP2.Proofs.H28.FreqGeometry

/-! Sum rectangular dyadic envelopes with different measured amplitudes
on the first bins. All later bins have a common amplitude ceiling. -/
namespace LegendreP2.Proofs.H28
open G28 Finset
noncomputable section

def geAxisSeries (w : ℕ → ℝ) (tail r : ℝ) (depth : ℕ) :=
  (∑ j ∈ range depth, w j*r^j) + tail*r^depth/(1-r)

theorem geSeries (J : Finset ℕ) (w : ℕ → ℝ) (tail r : ℝ) (depth : ℕ)
    (wr : ∀ j, 0 ≤ w j) (t0 : 0 ≤ tail) (r0 : 0 ≤ r) (r1 : r < 1)
    (after : ∀ j, depth ≤ j → w j ≤ tail) :
    (∑ j ∈ J, w j*r^j) ≤ geAxisSeries w tail r depth := by
  let F := J.filter (fun j => ¬j<depth)
  have high (j : ℕ) (hj : j ∈ F) : depth ≤ j := Nat.le_of_not_gt (mem_filter.mp hj).2
  have inj : Set.InjOn (fun j : ℕ => j-depth) F := by
    intro i hi j hj eq
    have := high i hi
    have := high j hj
    change i-depth=j-depth at eq
    omega
  have loc (j : ℕ) (hj : j ∈ F) : w j*r^j ≤ (tail*r^depth)*r^(j-depth) := by
    have eq := Nat.add_sub_of_le (high j hj)
    calc
      _ ≤ tail*r^j := mul_le_mul_of_nonneg_right (after j (high j hj)) (pow_nonneg r0 j)
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le (high j hj)]
  have geo : (∑ j ∈ F, r^(j-depth)) ≤ (1-r)⁻¹ := by
    rw [← sum_image (f:=fun j : ℕ => r^j) inj]
    exact ((summable_geometric_of_lt_one r0 r1).sum_le_tsum _ (fun _ _ => pow_nonneg r0 _)).trans_eq
      (tsum_geometric_of_lt_one r0 r1)
  rw [← sum_filter_add_sum_filter_not J (fun j => j < depth) (fun j => w j*r^j)]
  unfold geAxisSeries
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun j h => mem_range.mpr (mem_filter.mp h).2)
      (fun j _ _ => mul_nonneg (wr j) (pow_nonneg r0 j))
  · apply (sum_le_sum loc).trans
    rw [← mul_sum,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left geo (mul_nonneg t0 (pow_nonneg r0 _))

theorem geWeightedAxis (J : Finset ℕ) (w : ℕ → ℝ) (tail T p : ℝ) (depth : ℕ)
    (wr : ∀ j, 0 ≤ w j) (t0 : 0 ≤ tail) (tp : 0 ≤ T) (pp : 0 < p)
    (after : ∀ j, depth ≤ j → w j ≤ tail) :
    (∑ j ∈ J, w j*oddBoxTop T j^p) ≤ T^p*geAxisSeries w tail (dyadicRatio p) depth := by
  have r0 : 0 ≤ dyadicRatio p := Real.rpow_nonneg (by norm_num) _
  have r1 : dyadicRatio p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simp_rw [dyadic_monomial T _ p tp,show ∀ j : ℕ, w j*(T^p*dyadicRatio p^j) =
    T^p*(w j*dyadicRatio p^j) by intro j; ring]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geSeries J w tail (dyadicRatio p) depth wr t0 r0 r1 after)
    (Real.rpow_nonneg tp _)

#print axioms geSeries
#print axioms geWeightedAxis
end
end LegendreP2.Proofs.H28
