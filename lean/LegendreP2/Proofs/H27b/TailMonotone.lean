import LegendreP2.Proofs.G26.TailPower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! S5 ASSEMBLY §4, positive_b_bound. Uniform comparison for the finite
prime-shell numerator, the Vaaler weight and the square-root Poisson factor.
The four powers paid below include the window normalization. -/
noncomputable section
namespace LegendreP2.Proofs.H27b

private theorem shell_scale {L₀ L r h : ℝ} (h₀ : 0 < L₀) (hL : L₀ ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1-r*Real.exp (-h*L) ≤ (L/L₀)*(1-r*Real.exp (-h*L₀)) := by
  have ht := h₀.trans_le hL
  let q := L₀/L
  have hq : 0 ≤ q := div_nonneg h₀.le ht.le
  have hq' : q ≤ 1 := (div_le_one ht).mpr hL
  have he := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (-h*L)) (sub_nonneg.mpr hq') hq (sub_add_cancel 1 q)
  have hx : q * L = L₀ := div_mul_cancel₀ _ ht.ne'
  change Real.exp ((1-q)*0+q*(-h*L)) ≤ (1-q)*Real.exp 0+q*Real.exp (-h*L) at he
  rw [show (1-q)*0+q*(-h*L) = -h*L₀ by rw [← hx]; ring, Real.exp_zero] at he
  have hcomp : q*(1-r*Real.exp (-h*L)) ≤ 1-r*Real.exp (-h*L₀) := by
    nlinarith only [mul_le_mul_of_nonneg_left he hr,
      mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hr')]
  have hy := mul_le_mul_of_nonneg_left hcomp ht.le
  rw [← mul_assoc, mul_comm L q, hx] at hy
  rw [div_mul_eq_mul_div, le_div_iff₀ h₀, mul_comm _ L₀]
  exact hy

/-- Canonical form of each of the six positive Fourier costs after freezing
decreasing coefficients at the left endpoint. For the small-divisor tail
use r = 0, a = u = 1, b = v = 0. -/
def shellRay (C r h a b u v gap L : ℝ) : ℝ :=
  C * L * (1-r*Real.exp (-h*L)) * (a+b*L) * Real.sqrt (u+v*L) *
    Real.exp (-gap*L)

private theorem geom_nonneg {L r h : ℝ} (hL : 0 ≤ L) (hr : r ≤ 1) (hh : 0 ≤ h) :
    0 ≤ 1-r*Real.exp (-h*L) := by
  have he : Real.exp (-h*L) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith only [mul_le_mul_of_nonneg_right hr (Real.exp_pos (-h*L)).le, he]

/-- The entire elementary cost, with all three variable factors present, is
bounded on the closed ray. This is valid even for a shell of zero width. -/
theorem shellRay_le_left {C r h a b u v gap L₀ L : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r ≤ 1) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₀ : 0 < L₀) (hL : L₀ ≤ L) (hg : 4 ≤ gap*L₀) :
    shellRay C r h a b u v gap L ≤ shellRay C r h a b u v gap L₀ := by
  let s := L/L₀
  have hs : 1 ≤ s := (one_le_div h₀).mpr hL
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hsL : s*L₀ = L := div_mul_cancel₀ _ h₀.ne'
  have hl := h₀.le.trans hL
  have scale (x y : ℝ) (hx : 0 ≤ x) :
      x+y*L ≤ s*(x+y*L₀) := by
    rw [← hsL]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hs)]
  have hA := scale a b ha
  have hu₀ : 0 ≤ u+v*L₀ := by positivity
  have hS : Real.sqrt (u+v*L) ≤ s*Real.sqrt (u+v*L₀) := by
    have hsq : u+v*L ≤ s^2*(u+v*L₀) :=
      (scale u v hu).trans (mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs)] : s ≤ s^2) hu₀)
    simpa only [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0] using Real.sqrt_le_sqrt hsq
  let D := C*(1-r*Real.exp (-h*L₀))*(a+b*L₀)*Real.sqrt (u+v*L₀)/L₀^3
  have hg₀ := geom_nonneg h₀.le hr' hh
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hgap : 0 ≤ gap := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ gap*L₀) h₀
  have hterm := G26.tail_power D gap L₀ L 4 hD hgap h₀ hL (by simpa using hg)
  calc
    shellRay C r h a b u v gap L ≤
        C*L*(s*(1-r*Real.exp (-h*L₀)))*(s*(a+b*L₀))*
          (s*Real.sqrt (u+v*L₀))*Real.exp (-gap*L) := by
      unfold shellRay
      have hgL := geom_nonneg hl hr' hh
      gcongr
      all_goals first | exact shell_scale h₀ hL hr hr' | positivity
    _ = D*L^4*Real.exp (-gap*L) := by dsimp only [D,s]; field_simp <;> ring
    _ ≤ D*L₀^4*Real.exp (-gap*L₀) := hterm
    _ = shellRay C r h a b u v gap L₀ := by
      dsimp only [D,shellRay]; field_simp <;> ring

end LegendreP2.Proofs.H27b
