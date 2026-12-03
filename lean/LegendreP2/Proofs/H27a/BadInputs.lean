import LegendreP2.Proofs.G27.BadCheck

/-! S8 CERT_S8 §3. A finite-row test for the bad-square contribution,
using the two coprimality counts modulo 30. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton

def BadCheck (r : BandRow) (p : PositiveReceipt) (A H : ℚ) : Prop :=
  let e := r.tau*r.lo
  let hi := r.hi.getD 0
  r.Admissible ∧ r.DegreeTest 120 ∧ r.hi = some hi ∧ 130 ≤ r.lo ∧
    30 < A ∧ A+30 ≤ G27.badExpLower (r.a*e) ∧
    1 ≤ A * G27.badExpLower (-(e*r.V+1/2)) ∧ A ≤ G27.badExpLower H ∧
    (2*(8/30)^2*(H+1-e*r.V)/(e*A)+1/10^7)*(r.tau*hi) ≤ 2*(1-r.delta)*p.bad

instance (r : BandRow) (p : PositiveReceipt) (A H : ℚ) : Decidable (BadCheck r p A H) := by
  unfold BadCheck
  infer_instance

end LegendreP2.Proofs.H27a
