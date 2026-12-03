import LegendreP2.Proofs.H28.PriceDiscount

/-! S7 §IV. Check both Greaves branches without subtracting the
inconsistent endpoints of two almost equal increasing quadratic terms. -/
namespace LegendreP2.Proofs.H28
noncomputable section

def tangentPrice (c b d m l u t : ℚ) : ℚ :=
  let atT := c*t^2+b*t+d-m*t^2
  let slope := 2*(c-m)*t+b
  max (atT+slope*(l-t)) (atT+slope*(u-t))

private theorem rationalTangent (c b d m l u t : ℚ) {x : ℝ}
    (concave : c ≤ m) (lo : (l:ℝ) ≤ x) (hi : x ≤ u) :
    c*x^2+b*x+d-m*x^2 ≤ (tangentPrice c b d m l u t:ℝ) := by
  unfold tangentPrice
  push_cast
  apply tangentBand (t := (t:ℝ)) lo hi (by exact_mod_cast concave)
  · exact le_max_left _ _
  · exact le_max_right _ _

def clippedMarkPrice (l u tQ tL quad v m shift : ℚ) : ℚ :=
  let b := 2*m*shift
  let d := -m*shift^2
  max 0 (min (tangentPrice quad b d m l u tQ)
    (tangentPrice 0 (1+b) (d-v) m l u tL))

/-- The two rational tangent points need not be the exact maximizers. -/
theorem clippedMarkPrice_sound (l u tQ tL quad v m shift slope floor : ℚ)
    (nonneg : 0 ≤ m) (cc : quad ≤ m) (link : m*slope^2 ≤ floor)
    (x y w K : ℝ) (lo : (l:ℝ) ≤ x) (hi : x ≤ u) (small : (shift:ℝ) ≤ x)
    (disc : x-shift ≤ slope*y) (mult : (floor:ℝ) ≤ K)
    (weights : w ≤ quad*x^2 ∧ w ≤ x-v) :
    max 0 (w-K*y^2) ≤ (clippedMarkPrice l u tQ tL quad v m shift:ℝ) := by
  have nm : 0 ≤ (m:ℝ) := by exact_mod_cast nonneg
  have mK : (m:ℝ)*(slope:ℝ)^2 ≤ K := (by exact_mod_cast link :
    (m:ℝ)*(slope:ℝ)^2 ≤ (floor:ℝ)).trans mult
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr small) disc 2) nm
  have below : (m:ℝ)*(x-shift)^2 ≤ K*y^2 :=
    q.trans (by simpa [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right mK (sq_nonneg y))
  have first := rationalTangent quad (2*m*shift) (-m*shift^2) m l u tQ cc lo hi
  have last := rationalTangent 0 (1+2*m*shift) (-m*shift^2-v) m l u tL nonneg lo hi
  push_cast only [Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_sub,
    Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero] at first last
  unfold clippedMarkPrice
  rw [Rat.cast_max,Rat.cast_min,Rat.cast_zero]
  apply max_le_max_left _
  refine le_min ((sub_le_sub weights.1 below).trans ?_) ((sub_le_sub weights.2 below).trans ?_)
  · exact (by ring_nf at first ⊢; exact first)
  · exact (by ring_nf at last ⊢; exact last)

#print axioms clippedMarkPrice_sound
end
end LegendreP2.Proofs.H28
