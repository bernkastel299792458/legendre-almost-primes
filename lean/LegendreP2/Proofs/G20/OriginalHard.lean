import LegendreP2.Skeleton.Oscillation

/-! B5a. The signed and absolute-weight transforms on the original support,
as in S7/FOURIER_PROOF.md §1 and V5/BILINEAR_AUDIT.md. -/

namespace LegendreP2.Proofs.G20
open LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

private def transform (I : Finset ℕ) (v t : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ i ∈ I, (v i : ℂ) * fourierE (k*t i)

private lemma transform_im (I : Finset ℕ) (v t : ℕ → ℝ) (k : ℕ) :
    (transform I v t k).im = ∑ i ∈ I, v i * Real.sin (2*Real.pi*k*t i) := by
  simp [transform, Complex.im_sum, fourierE, Complex.exp_im, mul_assoc]

private lemma transform_re (I : Finset ℕ) (v t : ℕ → ℝ) (k : ℕ) :
    (transform I v t k).re = ∑ i ∈ I, v i * Real.cos (2*Real.pi*k*t i) := by
  simp [transform, Complex.re_sum, fourierE, Complex.exp_re, mul_assoc]

private lemma swap_weighted (I F : Finset ℕ) (v c : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ I, v i * (∑ k ∈ F, c k * f i k) =
      ∑ k ∈ F, c k * (∑ i ∈ I, v i * f i k) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private lemma weighted_poly (I : Finset ℕ) (w t : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ I, w i * vaalerPoly K (t i) =
      -∑ k ∈ Finset.Icc 1 K, vaalerW (k/(K+1 : ℝ))/(Real.pi*k) *
        (transform I w t k).im := by
  simp only [vaalerPoly, mul_neg, Finset.sum_neg_distrib, transform_im]
  congr 1
  conv_lhs =>
    enter [2, i, 2, 2, k]
    rw [mul_div_right_comm]
  exact swap_weighted _ _ _ _ _

private lemma weighted_fejer (I : Finset ℕ) (v t : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ I, v i * (fejerPoly K (t i) / (2*(K+1 : ℝ))) =
      (∑ i ∈ I, v i) / (2*(K+1 : ℝ)) +
      ∑ k ∈ Finset.Icc 1 K, ((1-k/(K+1 : ℝ))/(K+1 : ℝ)) * (transform I v t k).re := by
  let J : ℝ := K+1
  have hJ : 0 < J := by dsimp [J]; positivity
  have point (i : ℕ) :
      v i * (fejerPoly K (t i) / (2*J)) =
      v i / (2*J) + v i *
        ∑ k ∈ Finset.Icc 1 K, ((1-k/J)/J) * Real.cos (2*Real.pi*k*t i) := by
    unfold fejerPoly
    change v i * ((1 + 2 * ∑ k ∈ Finset.Icc 1 K, (1-k/J)*_) / (2*J)) = _
    have hsum : (∑ k ∈ Finset.Icc 1 K, ((1-k/J)/J) * Real.cos (2*Real.pi*k*t i)) =
        (∑ k ∈ Finset.Icc 1 K, (1-k/J) * Real.cos (2*Real.pi*k*t i))/J := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    generalize (∑ k ∈ Finset.Icc 1 K, (1-k/J) * Real.cos (2*Real.pi*k*t i)) = T
    ring
  change ∑ i ∈ I, v i * (fejerPoly K (t i) / (2*J)) = _
  simp only [point, Finset.sum_add_distrib, ← Finset.sum_div, transform_re]
  congr 1
  exact swap_weighted _ _ _ _ _

theorem originalHard_bound (h : VaalerBound) : OriginalHard := by
  intro I w t₀ t₁ K hK
  let J : ℝ := K+1
  let F := Finset.Icc 1 K
  let aw := fun i => |w i|
  let c := fun (k : ℕ) => vaalerW (k/J)/(Real.pi*k)
  let d := fun (k : ℕ) => (1-k/J)/J
  change |∑ i ∈ I, w i*(saw (t₀ i)-saw (t₁ i))| ≤ (∑ i ∈ I, aw i)/J +
    ∑ k ∈ F, (c k * ‖transform I w t₀ k - transform I w t₁ k‖ +
      d k * (‖transform I aw t₀ k‖ + ‖transform I aw t₁ k‖))
  have hJ : 0 < J := by dsimp [J]; positivity
  have ratio (k : ℕ) (hk : k ∈ F) : (k : ℝ)/J ∈ Set.Ioo 0 1 := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    constructor
    · exact div_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk₁)) hJ
    · apply (div_lt_one hJ).2
      dsimp [J]
      linarith [show (k : ℝ) ≤ K by exact_mod_cast hk₂]
  have hc (k : ℕ) (hk : k ∈ F) : 0 ≤ c k :=
    div_nonneg (h.1 _ (ratio k hk)).1 (by positivity)
  have hd (k : ℕ) (hk : k ∈ F) : 0 ≤ d k :=
    div_nonneg (sub_nonneg.mpr (ratio k hk).2.le) hJ.le
  let err := fun (t : ℕ → ℝ) => ∑ i ∈ I, w i * (saw (t i) - vaalerPoly K (t i))
  have error_bound (t : ℕ → ℝ) :
      |err t| ≤ (∑ i ∈ I, aw i)/(2*J) + ∑ k ∈ F, d k * ‖transform I aw t k‖ := by
    calc
      |err t| ≤ ∑ i ∈ I, |w i * (saw (t i) - vaalerPoly K (t i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, aw i * (fejerPoly K (t i) / (2*J)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h.2 K hK (t i)) (abs_nonneg _)
      _ = _ + ∑ k ∈ F, d k * (transform I aw t k).re := weighted_fejer _ _ _ _
      _ ≤ _ := by
        apply add_le_add_right
        exact Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (hd k hk)
  let P := fun (k : ℕ) => (transform I w t₀ k - transform I w t₁ k).im
  have decompose : ∑ i ∈ I, w i * (saw (t₀ i) - saw (t₁ i)) =
      (err t₀ - err t₁) - ∑ k ∈ F, c k * P k := by
    have h₀ := weighted_poly I w t₀ K
    have h₁ := weighted_poly I w t₁ K
    change ∑ i ∈ I, w i * vaalerPoly K (t₀ i) =
      -∑ k ∈ F, c k * (transform I w t₀ k).im at h₀
    change ∑ i ∈ I, w i * vaalerPoly K (t₁ i) =
      -∑ k ∈ F, c k * (transform I w t₁ k).im at h₁
    simp only [err, P, Complex.sub_im, mul_sub, Finset.sum_sub_distrib] at *
    linarith
  have poly_bound : |∑ k ∈ F, c k * P k| ≤ ∑ k ∈ F,
      c k * ‖transform I w t₀ k - transform I w t₁ k‖ := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul, abs_of_nonneg (hc k hk)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (hc k hk)
  rw [decompose]
  calc
    _ ≤ |err t₀ - err t₁| + |∑ k ∈ F, c k * P k| := abs_sub _ _
    _ ≤ (|err t₀| + |err t₁|) + |∑ k ∈ F, c k * P k| := by
      gcongr
      exact abs_sub _ _
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      linarith [error_bound t₀, error_bound t₁, poly_bound,
        show (∑ i ∈ I, aw i)/J = 2*((∑ i ∈ I, aw i)/(2*J)) by ring]

end
end LegendreP2.Proofs.G20
