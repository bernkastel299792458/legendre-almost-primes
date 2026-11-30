import LegendreP2.Skeleton.Numeric
import LegendreP2.Skeleton.SieveSquare

/-! S7 EXTENSION_PROOF, full Selberg denominator. Replay a rational
intercept separately on each half of the closed logarithmic window;
the upper exponential error is largest at the left endpoint. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton
noncomputable section

/-- The Taylor evaluation at x uses eight equal parts. -/
def gramExpLower (x : ℚ) := (expLowerSum (x/8) 18)^8

theorem gramExpLower_le {x : ℚ} (hx : 0 ≤ x) :
    (gramExpLower x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h : (expLowerSum (x/8) 18 : ℝ) ≤ Real.exp ((x:ℝ)/8) := by
    unfold expLowerSum
    push_cast
    exact Real.sum_le_exp_of_nonneg (div_nonneg (Rat.cast_nonneg.mpr hx) (by norm_num)) _
  have hpos : 0 ≤ expLowerSum (x/8) 18 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow := pow_le_pow_left₀ (Rat.cast_nonneg.mpr hpos : (0:ℝ) ≤ _) h 8
  rw [← Real.exp_nat_mul] at hpow
  simpa [gramExpLower, show (8:ℝ)*((x:ℝ)/8) = x by ring] using hpow

def gramSlabOK (rad a b x gain : ℚ) : Bool :=
  decide (0 ≤ rad ∧ 0 ≤ gain ∧ 0 ≤ x ∧ x ≤ rad*a/3 ∧
    0 ≤ 1332/1000-gain*b ∧ 12 ≤ (1332/1000-gain*b)*gramExpLower x)

/-- On a closed slab the certified gain is a lower bound on
(Gram − log R)/ell for every real ell in the slab. -/
theorem gramSlab_lower (full : type_of% full_gram) (rad a b x gain : ℚ)
    (ok : gramSlabOK rad a b x gain = true) (R ell : ℝ)
    (hR : 1 < R) (hlog : Real.log R = (rad:ℝ)*ell)
    (ha : (a:ℝ) ≤ ell) (hb : ell ≤ (b:ℝ)) :
    ((rad:ℝ)+gain)*ell ≤ gram (gramSupport R R) := by
  obtain ⟨hr, hg, hx, hxa, hlo, hcert⟩ := of_decide_eq_true ok
  have hr' : 0 ≤ (rad:ℝ) := by exact_mod_cast hr
  have hg' : 0 ≤ (gain:ℝ) := by exact_mod_cast hg
  have h1 : (x:ℝ) ≤ (rad:ℝ)*a/3 := by exact_mod_cast hxa
  have h2 : 0 ≤ 1332/1000-(gain:ℝ)*b := by
    have H := Rat.cast_le (K := ℝ) |>.mpr hlo
    push_cast at H
    exact H
  have h3 : 12 ≤ (1332/1000-(gain:ℝ)*b)*(gramExpLower x:ℝ) := by
    have H := Rat.cast_le (K := ℝ) |>.mpr hcert
    push_cast at H
    exact H
  have hxp : (x:ℝ) ≤ (rad:ℝ)*ell/3 := by
    linarith only [h1, mul_le_mul_of_nonneg_left ha hr']
  have hmax := h3.trans (mul_le_mul_of_nonneg_left
    ((gramExpLower_le hx).trans (Real.exp_le_exp.mpr hxp)) h2)
  have hden : 12 / Real.exp ((rad:ℝ)*ell/3) ≤ 1332/1000-(gain:ℝ)*b :=
    (div_le_iff₀ (Real.exp_pos _)).mpr hmax
  have ht : R^(-(1/3:ℝ)) = (Real.exp ((rad:ℝ)*ell/3))⁻¹ := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hR), hlog, ← Real.exp_neg]
    congr 1; ring
  have hbase := (full R hR.le).2.2
  rw [hlog, ht, ← div_eq_mul_inv] at hbase
  nlinarith only [hbase, hden, mul_le_mul_of_nonneg_left hb hg']

#print axioms gramSlab_lower
end
end LegendreP2.Proofs.G28
