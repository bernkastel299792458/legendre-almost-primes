import NestedCore
import CofactorMixedDensity

namespace LegendreP2.Proofs.S8ThreeBin
open LegendreP2.Skeleton G25 H25 K2 K2.PhaseSquareA S9Harmonic Finset LegendreP2.Interval
open S8CofactorBin (Rule floorAmp floor_sound)
open private floor_nonneg from CofactorMixedDensity
set_option maxHeartbeats 0

noncomputable abbrev support (v : SecondaryGram.Quote) := gramSupport (v.radius:ℝ) v.cut

structure FloorValid (v : SecondaryGram.Quote) : Prop where
  radius : 1 < (v.radius:ℝ)
  positive : 0 < (v.floor:ℝ)
  gram : (v.floor:ℝ) ≤ gram (support v)
  logarithm : Real.log v.radius ≤ (v.logHi:ℝ)

structure Chart where
  big : SecondaryGram.Quote
  mid : SecondaryGram.Quote
  small : SecondaryGram.Quote
  alpha : ℚ
  beta : ℚ

structure Rules where
  big : Rule
  mid : Rule
  small : Rule

def Rules.check (t : Rules) (v : Chart) (b : FlexSlab) :=
  t.big.check v.big b && t.mid.check v.mid b && t.small.check v.small b

def fee (t : Rules) (v : Chart) (r : BandRow) (e : AbelStep) (b : FlexSlab) : ℚ :=
  let x := b.highLog/(r.tau*r.lo)
  let a := v.alpha
  let d := v.beta
  let f := (1-a)*floorAmp t.big v.big b+a*(1-d)*floorAmp t.mid v.mid b+a*d*floorAmp t.small v.small b
  max 0 (min (r.U-r.V) (min (x-r.V) (curvature r*x^2)) - amplitude r e*f^2)

noncomputable def weights (v : Chart) := S8Mixed.nested (support v.big) (support v.mid) v.alpha
  (S8Mixed.blend (support v.mid) (support v.small) v.beta)

theorem fee_sound {r : BandRow} {e : AbelStep} {v : Chart} {b : FlexSlab} {n q p : ℕ}
    (t : Rules) (pe : LegendreInputs.PrimeEstimates) (ok : t.check v b=true)
    (pm : p ∈ pairSupport (r.kernel n) (support v.big) q) (nested : support v.small ⊆ support v.mid)
    (a0 : 0≤(v.alpha:ℝ)) (a1 : (v.alpha:ℝ)≤1) (d0 : 0≤(v.beta:ℝ)) (d1 : (v.beta:ℝ)≤1)
    (one : 1 < b.lowN) (lower : b.lowN≤p) (upper : p≤b.highN) (loglow : (b.lowLog:ℝ)≤Real.log p)
    (loghigh : Real.log p≤(b.highLog:ℝ)) (ell : 0<(r.tau:ℝ)*r.lo)
    (ell' : (r.tau:ℝ)*r.lo ≤ (r.tau:ℝ)*logX n) (K : 0≤(amplitude r e:ℝ)) (cur : 0≤(curvature r:ℝ))
    (fb : FloorValid v.big) (fm : FloorValid v.mid) (fs : FloorValid v.small)
    (wp : (r.kernel n).w p ≤ (curvature r:ℝ)*(Real.log p/((r.tau:ℝ)*r.lo))^2) :
    S8Mixed.shortfall (r.kernel n) (weights v) (amplitude r e) p ≤ (fee t v r e b:ℝ) := by
  obtain ⟨⟨hb,hm⟩,hs⟩ := (show (t.big.check v.big b = true ∧ t.mid.check v.mid b = true) ∧
    t.small.check v.small b = true by simpa only [Rules.check,Bool.and_eq_true] using ok)
  have pr := (mem_filter.mp pm).2.1
  have big := floor_sound t.big pe hb upper pr lower one loglow fb.radius fb.positive fb.gram fb.logarithm
  have mid := floor_sound t.mid pe hm upper pr lower one loglow fm.radius fm.positive fm.gram fm.logarithm
  have small := floor_sound t.small pe hs upper pr lower one loglow fs.radius fs.positive fs.gram fs.logarithm
  simp only [S8Mixed.supported,if_pos (mem_filter.mp pm).1] at big
  have cf := add_le_add (add_le_add (mul_le_mul_of_nonneg_left big (sub_nonneg.mpr a1))
    (mul_le_mul_of_nonneg_left mid (mul_nonneg a0 (sub_nonneg.mpr d1))))
    (mul_le_mul_of_nonneg_left small (mul_nonneg a0 d0))
  rw [← S8Mixed.three_singleton (support v.big) (support v.mid) (support v.small) nested] at cf
  have floor0 (z : Rule) (s : SecondaryGram.Quote) : 0 ≤ (floorAmp z s b:ℝ) := Rat.cast_nonneg.mpr (floor_nonneg _ _ _)
  have z : 0 ≤ (1-(v.alpha:ℝ))*(floorAmp t.big v.big b:ℝ)+(v.alpha:ℝ)*(1-(v.beta:ℝ))*(floorAmp t.mid v.mid b:ℝ)+
    (v.alpha:ℝ)*(v.beta:ℝ)*(floorAmp t.small v.small b:ℝ) :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr a1) (floor0 _ _))
      (mul_nonneg (mul_nonneg a0 (sub_nonneg.mpr d1)) (floor0 _ _))) (mul_nonneg (mul_nonneg a0 d0) (floor0 _ _))
  let x := (b.highLog:ℝ)/((r.tau:ℝ)*r.lo)
  have xu : Real.log p/((r.tau:ℝ)*r.lo) ≤ x := div_le_div_of_nonneg_right loghigh ell.le
  have lin : (r.kernel n).w p ≤ Real.log p/((r.tau:ℝ)*r.lo)-r.V := by
    have hh := div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ell ell'
    change min _ (min (Real.log p/Real.log (Real.exp ((r.tau:ℝ)*logX n)) - _) _) ≤ _
    rw [Real.log_exp]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (sub_le_sub_right hh _)
  have w := le_min (min_le_left _ _ : (r.kernel n).w p ≤ (r.U:ℝ)-r.V)
    (le_min (lin.trans (sub_le_sub_right xu _)) (wp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) ell.le) xu 2) cur)))
  unfold S8Mixed.shortfall fee
  push_cast
  exact max_le_max_left 0 (sub_le_sub w (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z cf 2) K))

#print axioms fee_sound
end LegendreP2.Proofs.S8ThreeBin
