import LegendreP2.Proofs.H28.DCSlab
import LegendreP2.Proofs.G28.FullGramSlab
import LegendreP2.Interval.Exp

/-! S7 and other finite hard rows. Rational data for a normalized
constant-frequency price. The shared certificate selects the larger
phase exponent at the two endpoints. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 LegendreP2.Interval
noncomputable section

structure DCWitness where
  slope : ℚ
  gram : GramWitness
  radiusPoint : ℚ
  invRoot : ℚ
  phasePoint : ℚ
  phaseCap : ℚ

def DCWitness.coefficient (w : DCWitness) (v : SpectralSplit) : ℚ :=
  match v.layout with
  | .ge => (156/100+1061*w.invRoot)^2
  | .lcm => 1396/1000+1408*w.invRoot+257234*w.invRoot^2

def DCWitness.check (w : DCWitness) (r : BandRow) (hi a b rad cut : ℚ) (v : SpectralSplit) : Bool :=
  let lo := r.lo*r.tau
  let top := hi*r.tau
  let gap := r.tau*(b+2*rad)-1/2
  decide (r.hi = some hi ∧ r.delta = 0 ∧ 0 < r.tau ∧ 0 < r.lo ∧
    0 < a ∧ a ≤ b ∧ 23 ≤ lo*a ∧ 11 ≤ rad*lo ∧ 0 < w.slope ∧ 0 ≤ v.dcCap ∧
    restrictedSlabOK rad cut lo top (w.slope-rad) w.gram ∧
    0 ≤ w.radiusPoint ∧ w.radiusPoint ≤ rad*lo/2 ∧ 0 ≤ w.invRoot ∧
    1 ≤ w.invRoot*gramExpLower w.radiusPoint ∧
    r.lo*gap ≤ w.phasePoint ∧ hi*gap ≤ w.phasePoint ∧
    (expPoint 18 w.phasePoint).hi ≤ w.phaseCap ∧
    oddAmplitude r a * primeRate lo a b * w.coefficient v * top * w.phaseCap ≤
      2*v.dcCap*((w.slope*lo)^2*((v.order:ℚ)+1)))

theorem rootCap (w : DCWitness) (t : ℝ) (h0 : 0 ≤ w.radiusPoint)
    (ht : (w.radiusPoint:ℝ) ≤ t) (hw : 0 ≤ w.invRoot)
    (price : 1 ≤ w.invRoot*gramExpLower w.radiusPoint) : Real.exp (-t) ≤ (w.invRoot:ℝ) := by
  have p : (1:ℝ) ≤ (w.invRoot:ℝ)*(gramExpLower w.radiusPoint:ℝ) := by exact_mod_cast price
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (p.trans (mul_le_mul_of_nonneg_left
    ((gramExpLower_le h0).trans (Real.exp_le_exp.mpr ht)) (by exact_mod_cast hw)))

theorem phaseCap (w : DCWitness) (u lo hi : ℚ) (L : ℝ)
    (hl : (lo:ℝ) ≤ L) (hh : L ≤ (hi:ℝ))
    (a : lo*u ≤ w.phasePoint) (b : hi*u ≤ w.phasePoint)
    (cap : (expPoint 18 w.phasePoint).hi ≤ w.phaseCap) : Real.exp ((u:ℝ)*L) ≤ w.phaseCap := by
  have max : (u:ℝ)*L ≤ (w.phasePoint:ℝ) := by
    rw [mul_comm]
    by_cases h : 0 ≤ (u:ℝ)
    · exact (mul_le_mul_of_nonneg_right hh h).trans (by exact_mod_cast b)
    · exact (mul_le_mul_of_nonpos_right hl (le_of_not_ge h)).trans (by exact_mod_cast a)
  exact ((Real.exp_le_exp.mpr max).trans (expPoint_sound 18 w.phasePoint).2).trans
    (by exact_mod_cast cap)

#print axioms rootCap
#print axioms phaseCap
end
end LegendreP2.Proofs.H28
