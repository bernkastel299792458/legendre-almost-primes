import FourierCusp
import LegendreP2.Skeleton.Oscillation

/-! Direct specialization to the existing project's frequency price. -/
namespace ClosedCusp
open Real Set Finset LegendreP2.Skeleton
open scoped BigOperators
noncomputable section

theorem frequency_summable {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hr : 1 ≤ R) (hab : A*B ≤ R) :
    Summable (fun k : ℕ => frequency A B ((k:ℝ)+1)) := by
  have hr0 : 0 < R := by linarith
  have hc : 0 < B/R := div_pos hb hr0
  have hA : A ≤ 1/(B/R) := by rw [one_div_div]; exact (le_div_iff₀ hb).mpr hab
  apply summable_of_sum_range_le (c:=continuousMass (B/R) B)
  · intro k; unfold frequency; positivity
  · intro n
    exact (sum_le_sum (fun k _ => frequency_le hc (by positivity) hA)).trans
      (partial_bound hc (div_le_self hb.le hr) n)

def lowFrequency (box : FourierBox) (l : ℝ) : ℝ := Real.pi*l/(box.u₀*box.v₀)
def highFrequency (box : FourierBox) (s : ℝ) : ℝ := box.u₁*box.v₁/(Real.pi*s)

theorem project_term (box : FourierBox) (l s : ℝ) (k : ℕ) :
    ((k:ℝ)+1)^(1/4:ℝ) * smoothPrice box (k+1) l s =
      Real.pi⁻¹ * frequency (lowFrequency box l) (highFrequency box s) ((k:ℝ)+1) := by
  unfold smoothPrice frequency lowFrequency highFrequency
  push_cast
  rw [powm3 (by positivity)]
  have low : Real.pi*((k:ℝ)+1)*l/(box.u₀*box.v₀) =
      Real.pi*l/(box.u₀*box.v₀)*((k:ℝ)+1) := by ring
  have high : box.u₁*box.v₁/(Real.pi*((k:ℝ)+1)*s) =
      box.u₁*box.v₁/(Real.pi*s)/((k:ℝ)+1) := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [low,high]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Summability and sharp upper bound for the actual stationary component of smoothPrice. -/
theorem smoothPrice_cusp (box : FourierBox) {l s R : ℝ} (hl : 0 ≤ l) (hs : 0 < s)
    (hr : 1 ≤ R) (hbox : lowFrequency box l * highFrequency box s ≤ R) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^(1/4:ℝ) * smoothPrice box (k+1) l s) ∧
    (∑' k : ℕ, ((k:ℝ)+1)^(1/4:ℝ) * smoothPrice box (k+1) l s) ≤
      ((16/3 - 16/(5*R^(1/4:ℝ))) / Real.pi) * (highFrequency box s)^(1/4:ℝ) := by
  have ha : 0 ≤ lowFrequency box l := div_nonneg (mul_nonneg Real.pi_pos.le hl) (mul_pos box.hu box.hv).le
  have hb : 0 < highFrequency box s := div_pos
    (mul_pos (box.hu.trans_le box.u_order) (box.hv.trans_le box.v_order)) (mul_pos Real.pi_pos hs)
  simp_rw [project_term]
  refine ⟨(frequency_summable ha hb hr hbox).mul_left _, ?_⟩
  rw [tsum_mul_left]
  have h := mul_le_mul_of_nonneg_left (cusp_majorant ha hb hr hbox) (inv_nonneg.mpr Real.pi_pos.le)
  convert h using 1 <;> ring

/-- Both axes of this original box have ratio at most two. Grouping is applied after this lemma. -/
theorem dyadic_smoothPrice_cusp (box : FourierBox) {l s : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hu : box.u₁ ≤ 2 * box.u₀) (hv : box.v₁ ≤ 2 * box.v₀) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^(1/4:ℝ) * smoothPrice box (k+1) l s) ∧
    (∑' k : ℕ, ((k:ℝ)+1)^(1/4:ℝ) * smoothPrice box (k+1) l s) ≤
      ((16/3 - 16/(5*(4*l/s)^(1/4:ℝ))) / Real.pi) * (highFrequency box s)^(1/4:ℝ) := by
  have hl := hs.trans_le hsl
  apply smoothPrice_cusp box hl.le hs
  · apply (le_div_iff₀ hs).mpr; linarith
  · have hprod : box.u₁*box.v₁ ≤ 4*(box.u₀*box.v₀) := by
      have := mul_le_mul hu hv ((box.hv.trans_le box.v_order).le) (by linarith [box.hu])
      linarith
    unfold lowFrequency highFrequency
    have hπ := Real.pi_pos
    have u0 := box.hu
    have v0 := box.hv
    field_simp
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hprod)]

#print axioms dyadic_smoothPrice_cusp

end
end ClosedCusp
