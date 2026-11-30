import LegendreP2.Skeleton.Oscillation

/-!
# B4a. Weighted Cauchy inequality for the reciprocal phase

S2/TYPE_II.md §1, Lemma 2, and the lcm branch of V5/BILINEAR_AUDIT.md.
We enlarge the nonnegative second moment to the full outer interval before
expanding the pairs of inner indices. The analytic input is B3b (`Spacing`).
-/

namespace LegendreP2.Proofs.G19

open LegendreP2.Skeleton
open scoped BigOperators ComplexConjugate

private theorem fourier_neg (t : ℝ) : fourierE (-t) = conj (fourierE t) := by
  simp only [fourierE, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

private theorem fourier_pair (t s : ℝ) :
    fourierE t * conj (fourierE s) = fourierE (t - s) := by
  rw [← fourier_neg, fourierE, fourierE, fourierE, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem signed_spacing (h : Spacing) {U R d : ℝ}
    (hU : 0 < U) (hR : 2*U ≤ R) (hd : d ≠ 0) :
    ‖∑ u ∈ fullAxis U R, fourierE (d/u)‖ ≤ spacingPrice U R |d| := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · simpa only [abs_of_neg hd, neg_neg] using h U R (-d) hU hR (neg_pos.mpr hd)
  · rw [abs_of_pos hd]
    have hneg := h U R d hU hR hd
    simpa only [neg_div, fourier_neg, ← map_sum, Complex.norm_conj] using hneg

private theorem pair_bound (h : Spacing) {U R Y : ℝ} (hU : 0 < U)
    (hR : 2*U ≤ R) (hY : 0 < Y) (v w : ℕ) :
    ‖∑ u ∈ fullAxis U R, fourierE (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u)‖ ≤
      if v = w then ((fullAxis U R).card : ℝ)
      else spacingPrice U R (Y*|(v : ℝ)⁻¹-(w : ℝ)⁻¹|) := by
  by_cases hvw : v = w
  · subst w
    simp [fourierE]
  · simp only [hvw, ↓reduceIte]
    have hvw' : (v : ℝ) ≠ (w : ℝ) := by exact_mod_cast hvw
    have hd : Y * ((v : ℝ)⁻¹ - (w : ℝ)⁻¹) ≠ 0 :=
      mul_ne_zero hY.ne' (sub_ne_zero.mpr (fun he => hvw' (inv_inj.mp he)))
    simpa only [abs_mul, abs_of_pos hY] using signed_spacing h hU hR hd

private theorem moment_identity (T J : Finset ℕ) (b : ℕ → ℂ) (Y : ℝ) :
    ((∑ u ∈ T, ‖∑ v ∈ J, b v * fourierE (Y/((u : ℝ)*v))‖^2 : ℝ) : ℂ) =
      ∑ v ∈ J, ∑ w ∈ J, (b v * conj (b w)) *
        ∑ u ∈ T, fourierE (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u) := by
  calc
    _ = ∑ u ∈ T, ∑ v ∈ J, ∑ w ∈ J, (b v * conj (b w)) *
          fourierE (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      calc
        _ = (b v * conj (b w)) *
            (fourierE (Y/((u : ℝ)*v)) * conj (fourierE (Y/((u : ℝ)*w)))) := by ring
        _ = _ := by
          rw [fourier_pair]
          apply congrArg ((b v * conj (b w)) * ·)
          apply congrArg fourierE
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Cauchy on the outer support, followed by the full-interval pair bounds. -/
theorem weightedSingle_bound (h : Spacing) : weightedSingle := by
  intro U R Y I J a b hU hR hY hI _
  let S (u : ℕ) := ∑ v ∈ J, b v * fourierE (Y/((u : ℝ)*v))
  let T := fullAxis U R
  have hmass : 0 ≤ ∑ u ∈ I, ‖a u‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS : singleSum I J a b Y = ∑ u ∈ I, a u * S u := by
    simp only [singleSum, S, Finset.mul_sum, mul_assoc]
  rw [hS]
  calc
    _ ≤ (∑ u ∈ I, ‖a u‖ * ‖S u‖)^2 := by
      simpa only [norm_mul] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun u => a u * S u)) 2
    _ ≤ (∑ u ∈ I, ‖a u‖^2) * ∑ u ∈ I, ‖S u‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun u => ‖a u‖) (fun u => ‖S u‖)
    _ ≤ (∑ u ∈ I, ‖a u‖^2) * ∑ u ∈ T, ‖S u‖^2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)) hmass
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hmass
      rw [← Complex.norm_of_nonneg (Finset.sum_nonneg (s := T) (f := fun u => ‖S u‖^2)
        (fun _ _ => sq_nonneg _)), moment_identity T J b Y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (pair_bound h hU hR hY v w)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end LegendreP2.Proofs.G19
