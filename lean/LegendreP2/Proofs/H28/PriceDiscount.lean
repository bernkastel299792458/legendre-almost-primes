import LegendreP2.Proofs.G28.TightSquare54

/-! S7 EXTENSION_PROOF §IV. Enclose the unpaid Selberg singleton
coefficient on a closed interval of marked-prime exponents. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28
noncomputable section

structure DiscountBand where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def DiscountBand.bound (b : DiscountBand) (curve v floor shift slope : ℚ) : ℚ :=
  max 0 (min (b.hi-v) (curve*b.hi^2) - floor*((b.lo-shift)/slope)^2)

/-- The upper price is the linear/quadratic Greaves minimum minus the
lower endpoint of the *squared* marked-prime Selberg coefficient. -/
theorem discountBand_sound (b : DiscountBand) (curve v floor shift slope : ℚ)
    (c : 0 ≤ b.lo ∧ shift ≤ b.lo ∧ 0 < slope ∧ 0 ≤ floor ∧ 0 ≤ curve)
    (x y charge multiplier : ℝ)
    (range : (b.lo:ℝ) ≤ x ∧ x ≤ b.hi)
    (w : charge ≤ x-v ∧ charge ≤ curve*x^2)
    (disc : x-shift ≤ slope*y) (mu : (floor:ℝ) ≤ multiplier) :
    max 0 (charge-multiplier*y^2) ≤ (b.bound curve v floor shift slope:ℝ) := by
  have lo : 0 ≤ (b.lo:ℝ) := by exact_mod_cast c.1
  have sh : (shift:ℝ) ≤ b.lo := by exact_mod_cast c.2.1
  have sp : 0 < (slope:ℝ) := by exact_mod_cast c.2.2.1
  have fl : 0 ≤ (floor:ℝ) := by exact_mod_cast c.2.2.2.1
  have cv : 0 ≤ (curve:ℝ) := by exact_mod_cast c.2.2.2.2
  have pos : 0 ≤ ((b.lo:ℝ)-shift)/slope := div_nonneg (sub_nonneg.mpr sh) sp.le
  have coef : ((b.lo:ℝ)-shift)/slope ≤ y := (div_le_iff₀ sp).mpr (by linarith only [range.1, disc])
  have weights : charge ≤ min ((b.hi:ℝ)-v) ((curve:ℝ)*(b.hi:ℝ)^2) := by
    exact le_min (w.1.trans (sub_le_sub_right range.2 _))
      (w.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lo.trans range.1) range.2 2) cv))
  have lower := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos coef 2) fl
  have lower' := lower.trans (mul_le_mul_of_nonneg_right mu (sq_nonneg _))
  unfold DiscountBand.bound
  push_cast
  exact max_le_max_left _ (sub_le_sub weights lower')

#print axioms discountBand_sound

/-- The maximum of a concave difference of squares, paid at once on the
whole mark range when its quadratic coefficient is negative. -/
theorem discountedPeak {x y shift slope curve m floor cap : ℝ}
    (hs : 0 < slope) (hm : 0 ≤ m) (hx : shift ≤ x)
    (hdisc : x-shift ≤ slope*y) (link : m*slope^2 ≤ floor)
    (gap : curve < m) (cost : curve*m*shift^2 ≤ (m-curve)*cap) :
    curve*x^2-floor*y^2 ≤ cap := by
  have pay := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hx) hdisc 2) hm
  have upper : m*(x-shift)^2 ≤ floor*y^2 :=
    pay.trans (by simpa [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right link (sq_nonneg y))
  have peak : (m-curve)*(curve*x^2-m*(x-shift)^2) ≤ curve*m*shift^2 := by
    nlinarith only [sq_nonneg ((m-curve)*x-m*shift)]
  exact (sub_le_sub_left upper (curve*x^2)).trans
    (le_of_mul_le_mul_left (peak.trans cost) (sub_pos.mpr gap))

#print axioms discountedPeak

/-- A tangent line dominates a concave quadratic throughout the bin.
This also covers an endpoint maximum and the linear branch of the
Greaves minimum by putting the appropriate value in `c`. -/
theorem tangentBand {x l u t c b d m z : ℝ} (lx : l ≤ x) (xu : x ≤ u)
    (concave : c ≤ m)
    (left : (c*t^2+b*t+d-m*t^2)+(2*(c-m)*t+b)*(l-t) ≤ z)
    (right : (c*t^2+b*t+d-m*t^2)+(2*(c-m)*t+b)*(u-t) ≤ z) :
    c*x^2+b*x+d-m*x^2 ≤ z := by
  have tangent : c*x^2+b*x+d-m*x^2 ≤
      (c*t^2+b*t+d-m*t^2)+(2*(c-m)*t+b)*(x-t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr concave) (sq_nonneg (x-t))]
  apply tangent.trans
  rcases le_total 0 (2*(c-m)*t+b) with pos | neg
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right xu t) pos) _).trans right
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right lx t) neg) _).trans left

#print axioms tangentBand
end
end LegendreP2.Proofs.H28
