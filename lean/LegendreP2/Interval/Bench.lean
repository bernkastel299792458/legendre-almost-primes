import LegendreP2.Interval.Tactic

/-! # Kernel benchmarks for finite certificate checks (blueprint §5)

Each command is timed by Lean. The decimal numerator is candidate data;
both endpoints of its cell are proved by evaluation of the expression.
-/

namespace LegendreP2.Interval.Bench

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option Elab.async false

#time theorem log1290 : Real.log 1290 * (3 / 25) < 155 := by
  interval_cert 20 4

-- Non-singleton environment; the certificate covers every real in [1,2].
#time theorem squareWindow {x : ℝ} (h : 1 ≤ x ∧ x ≤ 2) : x ^ (2 : ℤ) < 5 := by
  have hv : ∀ _ : ℕ, x ∈ (⟨1, 2⟩ : Box) := fun _ => by simpa [Box.mem_iff] using h
  simpa only [Expr.denote, Rat.cast_ofNat] using
    Expr.checkLT_sound 16 4 hv (.ipow (.var 0) 2) (.lit 5) (by decide +kernel)

#time theorem rationalPower : (2 : ℝ) ^ ((3 : ℝ) / 2) < 3 := by
  simpa only [Expr.denote, Rat.cast_ofNat, Rat.cast_div] using
    Expr.closedLT 30 12 (.pow (.lit 2) (.lit (3/2))) (.lit 3) (by decide +kernel)

-- Failed domain checks must propagate through an enclosing subtraction.
#time theorem rejectPole :
    Expr.checkLT 16 4 (fun _ => ⟨-1, 1⟩)
      (.sub (.div (.lit 1) (.var 0)) (.lit 10)) (.lit 0) = false := by decide +kernel

def cellNumerator : ℕ :=
  10610266217313876310127558916196374355213112653920230886285168111908551177145945189630106013423383312

#time theorem logExp100 :
    (cellNumerator : ℝ) / 10^100 < Real.log 2 + Real.exp (-1) ∧
    Real.log 2 + Real.exp (-1) < ((cellNumerator : ℝ) + 1) / 10^100 := by
  let l := (cellNumerator : ℚ) / 10^100
  let u := ((cellNumerator : ℚ) + 1) / 10^100
  have hv : ∀ _ : ℕ, (0 : ℝ) ∈ Box.point 0 := fun _ => by simpa using Box.point_sound 0
  simpa only [Expr.denote, l, u, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_add, Rat.cast_one, Rat.cast_neg] using
    Expr.checkCell_sound 352 112 hv (.add (.log (.lit 2)) (.exp (.lit (-1)))) l u (by decide +kernel)

#time theorem piSqrt : Real.sqrt 2 < Real.pi / 2 := by
  have hc : ((sqrtPoint 18 2).hi * 2 < (piBox 8).lo) := by decide +kernel
  have hl := (Rat.cast_lt (K := ℝ)).mpr hc
  push_cast at hl
  have hs := (sqrtPoint_sound 18 2).2
  have hp := (piBox_sound 8).1
  simp only [Rat.cast_ofNat] at hs
  linarith

#time theorem gammaWindow : (1 : ℝ) / 2 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 3 / 5 := by
  have hc : (1 / 2 : ℚ) < (gammaBox 31 8).lo ∧ (gammaBox 31 8).hi < 3 / 5 := by decide +kernel
  have hg := gammaBox_sound 31 8
  have hl := (Rat.cast_lt (K := ℝ)).mpr hc.1
  have hu := (Rat.cast_lt (K := ℝ)).mpr hc.2
  push_cast at hl hu
  exact ⟨hl.trans_le hg.1, hg.2.trans_lt hu⟩

end LegendreP2.Interval.Bench
