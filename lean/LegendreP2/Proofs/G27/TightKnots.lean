import LegendreP2.Proofs.G27.Tight
import LegendreP2.Proofs.G27.TightAbelCalc

/-! S7 [339,340]. Certify the three signed global Abel budgets on
the actual strict reciprocal-prime prefixes. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton
noncomputable section

def tightPrefix (n : ℕ) (a : ℚ) : ℝ := LegendreInputs.Hleft (tightRow.cut n a)
def tightCenter (n : ℕ) : ℝ :=
  Real.log ((13/25 : ℝ) * logX n) + LegendreInputs.mertensConstant

theorem tightKnot_sound (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hc : tightRow.Contains (logX n)) (a : ℚ) (ha : 7/100 ≤ a) :
    |tightPrefix n a - Real.log (a : ℝ) - tightCenter n| ≤ (tightKnotErr a : ℝ) := by
  let ell := (13/25 : ℝ) * logX n
  have hL : (339:ℝ) ≤ logX n := by
    have h := hc.1
    rw [show tightRow.lo = 339 by rfl, Rat.cast_ofNat] at h
    exact h
  have hel : (13/25:ℝ)*339 ≤ ell := by dsimp [ell]; linarith
  have hepos : 0 < ell := by linarith
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have har := Rat.cast_pos (K := ℝ) |>.mpr hapos
  let x := (13/25*339 : ℚ)*a
  have hx : 11 ≤ x := by dsimp [x]; linarith
  have hxp : (0:ℝ) < (x : ℝ) := by exact_mod_cast (by linarith : 0 < x)
  have hxl : (x : ℝ) ≤ (a:ℝ)*ell := by
    dsimp [x]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hel har.le]
  have hcut : tightRow.cut n a = Real.exp ((a:ℝ)*ell) := by
    change Real.exp ((tightRow.tau:ℝ)*logX n) ^ (a:ℝ) = _
    rw [show tightRow.tau = 13/25 by rfl, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
      ← Real.exp_mul]
    dsimp [ell]
    ring_nf
  have tier (s c : ℚ) (hsc : s ≤ x) (hp : 0 ≤ c)
      (hb : LegendreInputs.endpointBudget (s:ℝ) (c:ℝ)) :
      |tightPrefix n a - Real.log (a:ℝ) - tightCenter n| ≤ ((c / x^3 : ℚ) : ℝ) := by
    have H := hb (tightRow.cut n a) (by
      rw [hcut]
      exact Real.exp_le_exp.mpr ((Rat.cast_le.mpr hsc).trans hxl))
    have eqc : LegendreInputs.center (tightRow.cut n a) = Real.log (a:ℝ) + tightCenter n := by
      rw [LegendreInputs.center, hcut, Real.log_exp, Real.log_mul har.ne' hepos.ne']
      dsimp [tightCenter, ell]
      ring
    rw [eqc, ← sub_sub, hcut, Real.log_exp] at H
    change |LegendreInputs.Hleft (tightRow.cut n a) - _ - _| ≤ _
    rw [hcut, Rat.cast_div, Rat.cast_pow]
    exact H.trans (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hp) (pow_pos hxp 3)
      (pow_le_pow_left₀ hxp.le hxl 3))
  by_cases h23 : 23 ≤ x
  · change _ ≤ (( (if 23 ≤ x then 21/100 else 1) / x^3 : ℚ) : ℝ)
    rw [ite_eq_left h23]
    apply tier 23 (21/100) h23 (by norm_num)
    simpa using pe.h23
  · change _ ≤ (( (if 23 ≤ x then 21/100 else 1) / x^3 : ℚ) : ℝ)
    rw [ite_eq_right h23]
    apply tier 11 1 hx (by norm_num)
    simpa using pe.h11

def tightRootHeight (c : TightCell 34) : ℚ := tightMoney c.mainNum
def tightMarkedNegHeight (c : TightCell 15) : ℚ := -tightMoney c.mainNum
def tightAbsHeight (c : TightCell 15) : ℚ := tightMoney c.absNum

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem tightAbelPrices :
    tightAbelCap tightRootHeight (131/800) 0 tightRootCells ≤ tightMoney tightRootMainCap ∧
    tightAbelCap tightMarkedNegHeight (7/100) 0 tightMarkedCells ≤ -tightMoney tightMarkedMainFloor ∧
    tightAbelCap tightAbsHeight (7/100) 0 tightMarkedCells ≤ tightMoney tightMarkedAbsCap := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

end
end LegendreP2.Proofs.G27
