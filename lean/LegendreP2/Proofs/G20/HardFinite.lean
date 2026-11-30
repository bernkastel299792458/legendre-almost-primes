import LegendreP2.Skeleton.Oscillation

/-! The finite Vaaler and Fejér expansions for a complex-weighted hard window.
This is the summation step of S2/LEMMA_B_PLUS.md (D) and S7/FOURIER_PROOF.md §1. -/

namespace LegendreP2.Proofs.G20
open LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

variable {ι : Type*}

def hardSum (s : Finset ι) (w : ι → ℂ) (f : ι → ℝ) : ℂ :=
  ∑ i ∈ s, w i * (f i : ℂ)

private theorem hardSum_sub (s : Finset ι) (w : ι → ℂ) (f g : ι → ℝ) :
    hardSum s w (fun i => f i - g i) = hardSum s w f - hardSum s w g := by
  simp [hardSum, mul_sub, Finset.sum_sub_distrib]

private theorem hardSum_poly (s : Finset ι) (w : ι → ℂ) (t : ι → ℝ) (K : ℕ) :
    hardSum s w (fun i => vaalerPoly K (t i)) =
      -∑ k ∈ Finset.Icc 1 K,
        ((vaalerW (k/(K+1 : ℝ))/(Real.pi*k) : ℝ) : ℂ) *
          hardSum s w (fun i => Real.sin (2*Real.pi*k*t i)) := by
  classical
  simp only [hardSum, vaalerPoly, Complex.ofReal_neg, Complex.ofReal_sum,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

private theorem vaalerCoeff_nonneg (h : VaalerBound) {K k : ℕ}
    (hk : k ∈ Finset.Icc 1 K) :
    0 ≤ vaalerW (k/(K+1 : ℝ))/(Real.pi*k) := by
  have h1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have h2 : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hJ : 0 < (K+1 : ℝ) := by positivity
  have hz : k/(K+1 : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos h1 hJ, (div_lt_one hJ).2 (by linarith)⟩
  exact div_nonneg (h.1 _ hz).1 (mul_nonneg Real.pi_pos.le h1.le)

private theorem fejerCoeff_nonneg {K k : ℕ} (hk : k ∈ Finset.Icc 1 K) :
    0 ≤ 1-k/(K+1 : ℝ) := by
  have h2 : (k : ℝ) ≤ K := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity)).2 (by linarith)

/-- Each endpoint contributes the original absolute mass divided by `2(K+1)`.
Its positive-frequency Fejér terms use the absolute weights as well. -/
private theorem hard_endpoint (h : VaalerBound) (s : Finset ι) (w : ι → ℂ)
    (t : ι → ℝ) (K : ℕ) (hK : 1 ≤ K) (price : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.Icc 1 K,
      ‖hardSum s (fun i => (‖w i‖ : ℂ)) (fun i => Real.cos (2*Real.pi*k*t i))‖ ≤ price k) :
    ‖hardSum s w (fun i => saw (t i)) - hardSum s w (fun i => vaalerPoly K (t i))‖ ≤
      (∑ i ∈ s, ‖w i‖)/(2*(K+1 : ℝ)) +
        (∑ k ∈ Finset.Icc 1 K, (1-k/(K+1 : ℝ))*price k)/(K+1 : ℝ) := by
  classical
  let J : ℝ := K+1
  have hJ : 0 < J := by dsimp [J]; positivity
  let d (k : ℕ) : ℝ := 1-k/J
  let C (k : ℕ) : ℝ := ∑ i ∈ s, ‖w i‖ * Real.cos (2*Real.pi*k*t i)
  have hC (k : ℕ) (hk : k ∈ Finset.Icc 1 K) : C k ≤ price k := by
    have he : hardSum s (fun i => (‖w i‖ : ℂ)) (fun i => Real.cos (2*Real.pi*k*t i)) =
        (C k : ℂ) := by simp [hardSum, C]
    have hu := hc k hk
    rw [he, Complex.norm_real, Real.norm_eq_abs] at hu
    exact (le_abs_self _).trans hu
  have hFej : (∑ i ∈ s, ‖w i‖ * fejerPoly K (t i)) =
      (∑ i ∈ s, ‖w i‖) + 2*∑ k ∈ Finset.Icc 1 K, d k*C k := by
    simp only [fejerPoly, mul_add, mul_one, Finset.sum_add_distrib]
    congr 1
    simp only [← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [d, J]
    ring
  have hFej_le : (∑ k ∈ Finset.Icc 1 K, d k*C k) ≤
      ∑ k ∈ Finset.Icc 1 K, d k*price k :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hC k hk) (fejerCoeff_nonneg hk)
  rw [← hardSum_sub]
  calc
    _ ≤ ∑ i ∈ s, ‖w i * ((saw (t i) - vaalerPoly K (t i) : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖w i‖ * fejerPoly K (t i) / (2*J) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (h.2 K hK (t i)) (norm_nonneg _)
    _ = ((∑ i ∈ s, ‖w i‖) + 2*∑ k ∈ Finset.Icc 1 K, d k*C k)/(2*J) := by
      rw [← Finset.sum_div, hFej]
    _ ≤ ((∑ i ∈ s, ‖w i‖) + 2*∑ k ∈ Finset.Icc 1 K, d k*price k)/(2*J) := by
      gcongr
    _ = _ := by
      change _ = (∑ i ∈ s, ‖w i‖) / (2*J) +
        (∑ k ∈ Finset.Icc 1 K, d k * price k) / J
      ring

/-- Assemble the two endpoint errors with the sine-polynomial difference.
`gain` is the smaller of the trivial and derivative bounds per frequency. -/
theorem hard_finite (h : VaalerBound) (s : Finset ι) (w : ι → ℂ) (t₀ t₁ : ι → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (price gain : ℕ → ℝ)
    (hs : ∀ k ∈ Finset.Icc 1 K,
      ‖hardSum s w (fun i => Real.sin (2*Real.pi*k*t₀ i)) -
        hardSum s w (fun i => Real.sin (2*Real.pi*k*t₁ i))‖ ≤ 2*price k*gain k)
    (hc₀ : ∀ k ∈ Finset.Icc 1 K,
      ‖hardSum s (fun i => (‖w i‖ : ℂ)) (fun i => Real.cos (2*Real.pi*k*t₀ i))‖ ≤ price k)
    (hc₁ : ∀ k ∈ Finset.Icc 1 K,
      ‖hardSum s (fun i => (‖w i‖ : ℂ)) (fun i => Real.cos (2*Real.pi*k*t₁ i))‖ ≤ price k) :
    ‖hardSum s w (fun i => saw (t₀ i)) - hardSum s w (fun i => saw (t₁ i))‖ ≤
      (∑ i ∈ s, ‖w i‖)/(K+1 : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 K,
        price k * (vaalerW (k/(K+1 : ℝ))/(Real.pi*k)*gain k + (1-k/(K+1 : ℝ))/(K+1 : ℝ)) := by
  classical
  let J : ℝ := K+1
  let d (k : ℕ) : ℝ := 1-k/J
  let q (k : ℕ) : ℝ := vaalerW (k/J)/(Real.pi*k)
  let S (t : ι → ℝ) (k : ℕ) := hardSum s w (fun i => Real.sin (2*Real.pi*k*t i))
  let V (t : ι → ℝ) := hardSum s w (fun i => vaalerPoly K (t i))
  let A (t : ι → ℝ) := hardSum s w (fun i => saw (t i))
  have hV : ‖V t₀ - V t₁‖ ≤ ∑ k ∈ Finset.Icc 1 K, q k*(2*price k*gain k) := by
    have he : V t₀ - V t₁ = -(∑ k ∈ Finset.Icc 1 K, (q k : ℂ) * (S t₀ k - S t₁ k)) := by
      dsimp only [V]
      rw [hardSum_poly, hardSum_poly]
      simp only [mul_sub, Finset.sum_sub_distrib, S, q, J]
      abel
    rw [he, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ q k from vaalerCoeff_nonneg h hk)]
    exact mul_le_mul_of_nonneg_left (hs k hk) (vaalerCoeff_nonneg h hk)
  have he₀ := hard_endpoint h s w t₀ K hK price hc₀
  have he₁ := hard_endpoint h s w t₁ K hK price hc₁
  let E : ℝ := (∑ i ∈ s, ‖w i‖)/(2*J) + (∑ k ∈ Finset.Icc 1 K, d k*price k)/J
  change ‖A t₀ - V t₀‖ ≤ E at he₀
  change ‖A t₁ - V t₁‖ ≤ E at he₁
  rw [norm_sub_rev] at he₁
  calc
    ‖A t₀ - A t₁‖ ≤ ‖A t₀ - V t₀‖ + ‖V t₀ - V t₁‖ + ‖V t₁ - A t₁‖ := by
      rw [show A t₀ - A t₁ = (A t₀ - V t₀ + (V t₀ - V t₁)) + (V t₁ - A t₁) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ E + (∑ k ∈ Finset.Icc 1 K, q k*(2*price k*gain k)) + E := by gcongr
    _ = _ := by
      change _ = _ / J + 2 * ∑ k ∈ Finset.Icc 1 K, price k*(q k*gain k + d k/J)
      have hq : (∑ k ∈ Finset.Icc 1 K, q k*(2*price k*gain k)) =
          2*∑ k ∈ Finset.Icc 1 K, price k*(q k*gain k) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      have hcost : (∑ k ∈ Finset.Icc 1 K, price k*(q k*gain k + d k/J)) =
          (∑ k ∈ Finset.Icc 1 K, price k*(q k*gain k)) +
          (∑ k ∈ Finset.Icc 1 K, d k*price k)/J := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hq, hcost]
      dsimp only [E]
      ring

end
end LegendreP2.Proofs.G20
