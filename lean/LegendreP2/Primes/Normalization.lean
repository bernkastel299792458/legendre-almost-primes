import LegendreP2.Primes.Product

/-! F8 / P2, P4. The normalizations used by the absolute and relative
product bounds, and the odd-prime potential in L0b §2C. -/
namespace LegendreP2.Primes

theorem V_upper_of_normalized (hU : productUpper) {x : ℝ} (hx : 1 < x) :
    V x ≤ Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 + 1/(2*(Real.log x)^2)) := by
  have he := hU x hx
  unfold productNorm at he
  rw [Real.exp_neg]
  have hp := Real.exp_pos Real.eulerMascheroniConstant
  have hl := Real.log_pos hx
  field_simp at he ⊢
  linarith

theorem V_lower_of_normalized (hL : productLower) {x : ℝ} (hx : 285 ≤ x) :
    Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (1 - 1/(2*(Real.log x)^2)) ≤ V x := by
  have he := hL x hx
  unfold productNorm at he
  rw [Real.exp_neg]
  have hp := Real.exp_pos Real.eulerMascheroniConstant
  have hl := Real.log_pos (show 1 < x by linarith)
  field_simp at he ⊢
  linarith

theorem dimension_ratio {t K u v : ℝ} (h : dimension t K) (hu : 3 ≤ u)
    (huv : u ≤ v) (ht : t ≤ v) :
    V u * Real.log u / (V v * Real.log v) < K := by
  have he := h u v hu huv ht
  unfold productNorm at he
  have hl := Real.log_pos (show 1 < v by linarith)
  rw [div_lt_iff₀ (mul_pos (V_pos v) hl)]
  apply lt_of_mul_lt_mul_left (a := Real.exp Real.eulerMascheroniConstant) _ (Real.exp_pos _).le
  linarith

noncomputable def oddV (x : ℝ) : ℝ :=
  ∏ p ∈ (primesLT x).erase 2, (1-(p : ℝ)⁻¹)

theorem oddV_eq {x : ℝ} (hx : 2 < x) : oddV x = 2 * V x := by
  have h₂ : 2 ∈ primesLT x := by
    simp [primesLT, primesLE, Nat.le_floor_iff (by linarith : 0 ≤ x),
      hx, hx.le, Nat.prime_two]
  have he := Finset.prod_erase_mul (primesLT x) (fun p : ℕ => 1-(p : ℝ)⁻¹) h₂
  change oddV x * (1-(2 : ℝ)⁻¹) = V x at he
  linarith

/-- The tree uses a capped low potential below B and the actual odd product above B.
Inputs s,t to W are logarithmic coordinates. -/
noncomputable def mixedPotential (B s : ℝ) : ℝ :=
  if s < Real.log B then min 1 (Real.log B * oddV B / s) else oddV (Real.exp s)

private theorem scaled_mixed_low {B s : ℝ} (hs : 0 < s) (hsB : s < Real.log B) :
    s * mixedPotential B s = min s (Real.log B * oddV B) := by
  rw [mixedPotential, ite_eq_left hsB, mul_min_of_nonneg _ _ hs.le, mul_one]
  congr 1
  field_simp

private theorem high_ratio {B K a b : ℝ} (hB : 3 ≤ B) (h : dimension B K)
    (ha : B ≤ a) (hab : a ≤ b) :
    Real.log a * oddV a < K * (Real.log b * oddV b) := by
  have he := h a b (hB.trans ha) hab (ha.trans hab)
  unfold productNorm at he
  rw [oddV_eq (by linarith), oddV_eq (by linarith)]
  have hp := Real.exp_pos Real.eulerMascheroniConstant
  have hh : Real.log a * V a < K * (Real.log b * V b) := by
    apply lt_of_mul_lt_mul_left (a := Real.exp Real.eulerMascheroniConstant) _ hp.le
    linarith
  linarith

theorem mixed_dimension {B K s t : ℝ} (hB : 3 ≤ B) (hK : 1 ≤ K)
    (h : dimension B K) (hs : 0 < s) (hst : s ≤ t) :
    s * mixedPotential B s ≤ K * (t * mixedPotential B t) := by
  have hB0 : 0 < B := by linarith
  have hOB : 0 < oddV B := by rw [oddV_eq (by linarith)]; positivity [V_pos B]
  have hlog := Real.log_pos (show 1 < B by linarith)
  by_cases ht : t < Real.log B
  · rw [scaled_mixed_low hs (hst.trans_lt ht), scaled_mixed_low (hs.trans_le hst) ht]
    have hmin : 0 ≤ min t (Real.log B * oddV B) := le_min (hs.trans_le hst).le (mul_pos hlog hOB).le
    exact (min_le_min_right _ hst).trans (le_mul_of_one_le_left hmin hK)
  have hb := (Real.log_le_iff_le_exp hB0).mp (le_of_not_gt ht)
  simp only [mixedPotential, ite_eq_right ht]
  by_cases hsmall : s < Real.log B
  · rw [ite_eq_left hsmall, mul_min_of_nonneg _ _ hs.le, mul_one, show s * (Real.log B * oddV B / s) = Real.log B * oddV B by field_simp]
    have he := high_ratio hB h le_rfl hb
    rw [Real.log_exp] at he
    exact (min_le_right _ _).trans he.le
  · rw [ite_eq_right hsmall]
    have he := high_ratio hB h ((Real.log_le_iff_le_exp hB0).mp (le_of_not_gt hsmall))
      (Real.exp_le_exp.mpr hst)
    simpa using he.le

end LegendreP2.Primes
