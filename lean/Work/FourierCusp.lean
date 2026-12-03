import CuspSum

/-! Direct Fourier interface. Frequencies start at k=1. The exponent 1/4 comes
from the stationary term in a single dyadic box. -/
namespace ClosedCusp
open Real Finset
open scoped BigOperators
noncomputable section

def frequency (A B x : ℝ) : ℝ :=
  x^(-(3/4):ℝ) * min 1 (min (A*x) (B/x))

theorem frequency_le {A B c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hA : A ≤ 1/c) : frequency A B x ≤ val c B x := by
  have hpow := (Real.rpow_pos_of_pos hx (-(3/4):ℝ)).le
  unfold val selected
  by_cases hB : x ≤ B
  · rw [ite_eq_left hB]
    by_cases hC : x ≤ c
    · rw [ite_eq_left hC]
      calc
        frequency A B x ≤ x^(-(3/4):ℝ)* (A*x) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hpow
        _ ≤ x^(-(3/4):ℝ)* ((1/c)*x) := by gcongr
        _ = _ := by simp only [lowArc,Arc.val]; rw [powm3 hx]; field_simp
    · rw [ite_eq_right hC]
      exact (mul_le_mul_of_nonneg_left (min_le_left 1 _) hpow).trans_eq
        (by simp [midArc,Arc.val])
  · rw [ite_eq_right hB]
    calc
      frequency A B x ≤ x^(-(3/4):ℝ)*(B/x) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hpow
      _ = _ := by simp only [tailArc,Arc.val]; rw [powm7 hx]; ring

/-- Closed, non-discretized uniform bound for the Fourier cusp with three discounts. -/
theorem cusp_majorant {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hr : 1 ≤ R) (hab : A*B ≤ R) :
    (∑' k : ℕ, frequency A B ((k:ℝ)+1)) ≤
      (16/3 - 16/(5*R^(1/4:ℝ))) * B^(1/4:ℝ) := by
  have hr0 : 0 < R := by linarith
  have hc : 0 < B/R := div_pos hb hr0
  have hcb : B/R ≤ B := div_le_self hb.le hr
  have hA : A ≤ 1/(B/R) := by
    rw [one_div_div]
    exact (le_div_iff₀ hb).mpr hab
  have bound : (∑' k : ℕ, frequency A B ((k:ℝ)+1)) ≤ continuousMass (B/R) B := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      unfold frequency
      positivity
    · intro n
      exact (Finset.sum_le_sum (fun k _ => frequency_le hc (by positivity) hA)).trans
        (partial_bound hc hcb n)
  convert bound using 1
  unfold continuousMass
  rw [Real.div_rpow hb.le hr0.le]
  ring

theorem cusp_fourier_sum {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hr : 1 ≤ R) (hab : A*B ≤ R) :
    (∑' k : ℕ, (((k:ℝ)+1)^(1/4:ℝ) / (Real.pi*((k:ℝ)+1))) *
      min 1 (min (A*((k:ℝ)+1)) (B/((k:ℝ)+1)))) ≤
      ((16/3 - 16/(5*R^(1/4:ℝ))) / Real.pi) * B^(1/4:ℝ) := by
  have heq (k : ℕ) : (((k:ℝ)+1)^(1/4:ℝ) / (Real.pi*((k:ℝ)+1))) *
      min 1 (min (A*((k:ℝ)+1)) (B/((k:ℝ)+1))) = Real.pi⁻¹ * frequency A B ((k:ℝ)+1) := by
    unfold frequency
    rw [powm3 (by positivity)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [heq]
  rw [tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (cusp_majorant ha hb hr hab) (inv_nonneg.mpr Real.pi_pos.le)
  convert h using 1 <;> ring
#print axioms cusp_fourier_sum

end
end ClosedCusp

