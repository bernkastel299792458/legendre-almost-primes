import Generic
import PrimeUnits
import LegendreP2.Proofs.G28.AnalyticWheel

namespace ClosedCusp.SmoothWheel
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 WheelDomain Finset

/-- This form of the wheel transfer also prices the marked quotients when the inner band is nonempty. -/
theorem wheel_height (j : BlockJob) (s : AbelStep) (point : j.model=.pointwise)
    (base : Block16.row.a ≤ s.lo) (wheel : WheelCountJob Block16.row s) :
    PrimeHeightJob Block16.row j s := by
  intro n hn hc q hq hstart
  let r := Block16.row
  let k := r.kernel n
  have valid := (G21.band_geometry r n hn hc (by decide +kernel) Block16.row_degree).1
  have prime := (Nat.mem_primesBelow.mp hq).2
  have zq : k.z ≤ (q:ℝ) := (Real.rpow_le_rpow_of_exponent_le valid.base.le (by exact_mod_cast base)).trans hstart
  have bal : 1 = k.U+2*k.V := by
    change 1 = (r.U:ℝ)+2*(r.V:ℝ);unfold BandRow.V;push_cast;ring
  have paid := wheel n hn hc q ⟨hq,hstart⟩
  rw [point]
  change outerCharge r n q ≤ r.unitMass n*s.height/q + 0
  rw [add_zero,outerCharge_eq_quotient _ _ _ prime.pos]
  apply le_trans _ paid
  unfold quotientMass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v hv
  have vp : 0 < v := (Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1
  have mark := markCharge_le_rough k valid.base bal q v prime.pos zq vp
  have wpos : 0 ≤ windowWeight n r.delta (v*q) := by
    unfold windowWeight;split_ifs <;> first | exact le_max_left _ _ | norm_num
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left mark wpos

theorem cap_paid {domain : WheelDomain} {blocks : List (ℕ × ℕ)} (caps : domain.CapTable blocks)
    (t : CapTree) (j : BlockJob) (s : AbelStep) (point : j.model=.pointwise)
    (base : Block16.row.a ≤ s.lo) (ok : t.check domain blocks Block16.row 228 s = true) :
    PrimeHeightJob Block16.row j s :=
  wheel_height j s point base (t.job caps rfl ok)

#print axioms wheel_height
#print axioms cap_paid
end ClosedCusp.SmoothWheel
