import LegendreP2.Proofs.G01.N2
import LegendreP2.Interval.Basic

/-! # N3 — one arithmetic certificate node (blueprint §2, C0–C1)

Read each skeleton box as an F4 closed interval. For multiplication F4
selects corners by sign, while the checker takes extrema of all four.
Log certificates bound the exponentials of the proposed output endpoints.
-/

namespace LegendreP2.Proofs.G01
open LegendreP2.Skeleton

private def asBox (a : RatBox) : Interval.Box := ⟨a.lo, a.hi⟩

private theorem holds_of_fits {a out : RatBox} {x : ℝ}
    (h : a.fits out = true) (hx : x ∈ asBox a) : out.Holds x := by
  obtain ⟨hl, hu⟩ : out.lo ≤ a.lo ∧ a.hi ≤ out.hi := of_decide_eq_true h
  exact ⟨(Rat.cast_le.mpr hl).trans hx.1, hx.2.trans (Rat.cast_le.mpr hu)⟩

private theorem mul_bounds (a b : RatBox) :
    (a.mul b).lo ≤ ((asBox a).mul (asBox b)).lo ∧
    ((asBox a).mul (asBox b)).hi ≤ (a.mul b).hi := by
  have lower (v w : ℚ) :
      WithBot.unbotD 0 (min (some v : WithBot ℚ) (some w)) = min v w := rfl
  have upper (v w : ℚ) :
      WithTop.untopD 0 (max (some v : WithTop ℚ) (some w)) = max v w := rfl
  have lowerSingle (v : ℚ) : WithBot.unbotD 0 (some v) = v := rfl
  have upperSingle (v : ℚ) : WithTop.untopD 0 (some v) = v := rfl
  unfold Interval.Box.mul Inclusion.Interval.mul
  split_ifs <;>
    simp only [asBox, RatBox.mul, Interval.Box.endpoints, Interval.Box.asInterval,
      Inclusion.Interval.mulBound, lower, upper, lowerSingle, upperSingle] <;>
    constructor <;> (try first | apply le_min | apply max_le) <;>
    simp [min_le_iff, le_max_iff]

theorem checkOp_sound (op : CalcOp) (a b out : RatBox) (x y : ℝ)
    (hx : a.Holds x) (hy : b.Holds y) (hc : checkOp op a b out = true) :
    out.Holds (op.eval x y) := by
  have ha : x ∈ asBox a := hx
  have hb : y ∈ asBox b := hy
  cases op with
  | add => exact holds_of_fits hc (Interval.Box.add_sound ha hb)
  | neg =>
    apply holds_of_fits hc
    simpa [Interval.Box.mem_iff, Interval.Box.sub, Interval.Box.point, asBox, CalcOp.eval]
      using Interval.Box.sub_sound (Interval.Box.point_sound 0) ha
  | mul =>
    have hxy := Interval.Box.mul_sound ha hb
    obtain ⟨hl, hu⟩ := mul_bounds a b
    exact holds_of_fits hc ⟨(Rat.cast_le.mpr hl).trans hxy.1, hxy.2.trans (Rat.cast_le.mpr hu)⟩
  | inv =>
    simp only [checkOp, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply holds_of_fits hc.2
    apply Interval.Box.inv_sound ha
    simp [Interval.Box.inv, asBox, hc.1, one_div]
  | exp k m =>
    simp only [checkOp, Bool.and_eq_true] at hc
    obtain ⟨⟨hl, hu⟩, hfit⟩ := hc
    exact holds_of_fits hfit
      ⟨(G01.expBox_sound _ _ _ hl).1.trans (Real.exp_le_exp.mpr hx.1),
       (Real.exp_le_exp.mpr hx.2).trans (G01.expBox_sound _ _ _ hu).2⟩
  | log k m =>
    simp only [checkOp, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hl, hu⟩, hlow, hhigh⟩ := hc
    have h₁ := (G01.expBox_sound _ _ _ hl).2.trans ((Rat.cast_le.mpr hlow).trans hx.1)
    have h₂ := hx.2.trans ((Rat.cast_le.mpr hhigh).trans (G01.expBox_sound _ _ _ hu).1)
    have hpos := (Real.exp_pos _).trans_le h₁
    exact ⟨(Real.le_log_iff_exp_le hpos).2 h₁, (Real.log_le_iff_le_exp hpos).2 h₂⟩

end LegendreP2.Proofs.G01
