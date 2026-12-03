import LegendreP2.Proofs.H27a.DirectedAbel

namespace ClosedCusp.CutAxisJoin
open LegendreP2.Skeleton LegendreP2.Proofs.H27a

def stop (lo : ℚ) : List PrimeCell → ℚ
  | [] => lo
  | c :: cs => stop c.hi cs

theorem append {r : BandRow} {n : ℕ} (lo : ℚ) (left right : List PrimeCell)
    (hleft : AxisLower r n lo left)
    (hright : AxisLower r n (stop lo left) right) :
    AxisLower r n lo (left ++ right) := by
  induction left generalizing lo with
  | nil => exact hright
  | cons c cs ih => exact ⟨hleft.1, ih c.hi hleft.2 hright⟩

#print axioms append
end ClosedCusp.CutAxisJoin
