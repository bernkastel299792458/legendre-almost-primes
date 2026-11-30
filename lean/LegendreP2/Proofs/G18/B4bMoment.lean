import LegendreP2.Skeleton.Oscillation

/-! B4b, S2 PRIME §P1. Cauchy–Schwarz enlarges the outer support before
the complex square is expanded. Conjugation permits a single sign for the phase. -/

namespace LegendreP2.Proofs.G18
open LegendreP2.Skeleton
open scoped ComplexConjugate

private theorem fourier_conj (s : ℝ) : conj (fourierE s) = fourierE (-s) := by
  unfold fourierE
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp [mul_neg]
  exact Or.inl (star_ofNat 2)

private theorem fourier_product (s t : ℝ) :
    fourierE s * conj (fourierE t) = fourierE (s-t) := by
  rw [fourier_conj]
  unfold fourierE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem pair_norm (S : Finset ℕ) (d Y : ℝ) :
    ‖∑ u ∈ S, fourierE (Y*d/u)‖ = ‖∑ u ∈ S, fourierE (-(Y*|d|)/u)‖ := by
  rcases le_total d 0 with h | h
  · simp [abs_of_nonpos h]
  · rw [abs_of_nonneg h, ← Complex.norm_conj (∑ u ∈ S, _)]
    simp [map_sum, fourier_conj, neg_div]

theorem oddSingle_sq_le (I J : Finset ℕ) (U Y : ℝ) (A B : ℕ → ℂ)
    (hI : I ⊆ oddAxis U) (hA : ∀ u ∈ I, ‖A u‖ ≤ 1) (hB : ∀ v ∈ J, ‖B v‖ ≤ 1) :
    ‖singleSum I J A B Y‖^2 ≤ (I.card : ℝ) *
      (∑ v ∈ J, ∑ w ∈ J, ‖∑ u ∈ oddAxis U, fourierE (-(Y*|(v:ℝ)⁻¹-(w:ℝ)⁻¹|)/u)‖) := by
  classical
  let row (u : ℕ) := ∑ v ∈ J, B v * fourierE (Y / ((u : ℝ) * v))
  let phase (u v w : ℕ) := fourierE (Y * ((v:ℝ)⁻¹ - (w:ℝ)⁻¹) / u)
  let coeff (v w : ℕ) := B v * conj (B w)
  have hrowbound : ‖singleSum I J A B Y‖ ≤ ∑ u ∈ I, ‖row u‖ := by
    have hs : singleSum I J A B Y = ∑ u ∈ I, A u * row u := by
      simp [singleSum, row, Finset.mul_sum, mul_assoc]
    rw [hs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hA u hu)
  have hsquare : ‖singleSum I J A B Y‖^2 ≤
      (I.card : ℝ) * ∑ u ∈ oddAxis U, ‖row u‖^2 := by
    calc
      _ ≤ (∑ u ∈ I, ‖row u‖)^2 := by gcongr
      _ ≤ (I.card : ℝ) * ∑ u ∈ I, ‖row u‖^2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun u => ‖row u‖)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)
  have hrow (u : ℕ) : ((‖row u‖^2 : ℝ) : ℂ) =
      ∑ v ∈ J, ∑ w ∈ J, coeff v w * phase u v w := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [row, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := J) (t := J)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    unfold coeff phase
    rw [show (B v * fourierE (Y / ((u : ℝ) * v))) *
        (conj (B w) * conj (fourierE (Y / ((u : ℝ) * w)))) =
        B v * conj (B w) * (fourierE (Y / ((u : ℝ) * v)) *
          conj (fourierE (Y / ((u : ℝ) * w)))) by ring, fourier_product]
    congr 2
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hexpand : ((∑ u ∈ oddAxis U, ‖row u‖^2 : ℝ) : ℂ) =
      ∑ v ∈ J, ∑ w ∈ J, coeff v w * ∑ u ∈ oddAxis U, phase u v w := by
    simp only [Complex.ofReal_sum, hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  refine hsquare.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    _ = ‖((∑ u ∈ oddAxis U, ‖row u‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ _ := by
      rw [hexpand]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      rw [norm_mul]
      rw [← pair_norm (oddAxis U) ((v:ℝ)⁻¹ - (w:ℝ)⁻¹) Y]
      apply mul_le_of_le_one_left (norm_nonneg _)
      simpa [coeff, norm_mul, Complex.norm_conj] using
        mul_le_mul (hB v hv) (hB w hw) (norm_nonneg (B w)) zero_le_one

end LegendreP2.Proofs.G18
