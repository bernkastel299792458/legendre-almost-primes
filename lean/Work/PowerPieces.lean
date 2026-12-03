import ClosedCusp

namespace ClosedCusp
open Real Set
noncomputable section

structure Arc where
  amp : ℝ
  expo : ℝ
  integralOffset : ℝ
  slopeOffset : ℝ
  convexPart : ℝ

def Arc.val (s : Arc) (x : ℝ) := s.amp * x ^ s.expo
def Arc.d (s : Arc) (x : ℝ) := (s.amp * s.expo) * x ^ (s.expo-1)
def Arc.dd (s : Arc) (x : ℝ) := (s.amp * s.expo * (s.expo-1)) * x ^ (s.expo-1-1)
def Arc.F (s : Arc) (x : ℝ) := s.integralOffset + s.amp/(s.expo+1) * x^(s.expo+1)
def Arc.H (s : Arc) (x : ℝ) := s.slopeOffset + s.convexPart * s.d x
def Arc.pot (s : Arc) (j : ℝ) := potential j s.val s.d s.F s.H
def Arc.budget (s : Arc) (x : ℝ) := s.F x + s.H x/8

theorem Arc.dval (s : Arc) {x : ℝ} (hx : 0 < x) : HasDerivAt s.val (s.d x) x := by
  unfold val d
  convert (Real.hasDerivAt_rpow_const (p:=s.expo) (Or.inl hx.ne')).const_mul s.amp using 1 <;> ring

theorem Arc.dslope (s : Arc) {x : ℝ} (hx : 0 < x) : HasDerivAt s.d (s.dd x) x := by
  unfold d dd
  convert (Real.hasDerivAt_rpow_const (p:=s.expo - 1) (Or.inl hx.ne')).const_mul (s.amp*s.expo) using 1 <;> ring

theorem Arc.dprim (s : Arc) {x : ℝ} (hx : 0 < x) (hp : s.expo + 1 ≠ 0) :
    HasDerivAt s.F (s.val x) x := by
  unfold F val
  convert ((Real.hasDerivAt_rpow_const (p:=s.expo + 1) (Or.inl hx.ne')).const_mul (s.amp/(s.expo+1))).const_add s.integralOffset using 1
  · try simp only [add_sub_cancel_right]
    field_simp <;> ring

theorem Arc.dcurv (s : Arc) {x : ℝ} (hx : 0 < x) :
    HasDerivAt s.H (s.convexPart * s.dd x) x := by
  exact ((s.dslope hx).const_mul s.convexPart).const_add s.slopeOffset

theorem Arc.decreases (s : Arc) {j a b : ℝ} (ha : 0 < a)
    (ja : j ≤ a) (ab : a ≤ b) (bj : b ≤ j+1) (hp : s.expo + 1 ≠ 0)
    (nonneg : 0 ≤ s.convexPart*(s.amp*s.expo*(s.expo-1)))
    (major : s.amp*s.expo*(s.expo-1) ≤ s.convexPart*(s.amp*s.expo*(s.expo-1))) :
    s.pot j b ≤ s.pot j a := by
  apply potential_le ja ab bj (dd:=s.dd) (dh:=fun x => s.convexPart * s.dd x)
  · intro x hx
    have h := ha.trans_le hx.1
    exact ⟨s.dval h,s.dslope h,s.dprim h hp,s.dcurv h⟩
  · intro x hx
    have h0 := Real.rpow_nonneg (ha.trans_le hx.1).le (s.expo-1-1)
    unfold dd
    rw [← mul_assoc]
    exact ⟨mul_nonneg nonneg h0,mul_le_mul_of_nonneg_right major h0⟩

theorem Arc.join_at {s t : Arc} {j c : ℝ} (jc : j ≤ c) (cj : c ≤ j+1)
    (val : t.val c = s.val c) (slope : t.d c ≤ s.d c)
    (prim : t.budget c = s.budget c) : t.pot j c ≤ s.pot j c := by
  unfold Arc.pot potential
  unfold Arc.budget at prim
  rw [val]
  nlinarith [mul_nonneg (kernel_bounds jc cj).1 (sub_nonneg.mpr slope)]

def lowArc (c : ℝ) : Arc := ⟨1/c, 1/4, 0, 0, 0⟩
def midArc (c : ℝ) : Arc := ⟨1, -(3/4), -(16/5)*c^(1/4:ℝ),
    3/4*c^(-(7/4):ℝ),1⟩
def tailArc (c B : ℝ) : Arc := ⟨B, -(7/4),
    16/3*B^(1/4:ℝ) - 16/5*c^(1/4:ℝ),
    3/4*c^(-(7/4):ℝ) + B^(-(7/4):ℝ),1⟩

end
end ClosedCusp


