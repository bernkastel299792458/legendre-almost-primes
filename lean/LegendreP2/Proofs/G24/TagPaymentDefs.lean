import LegendreP2.Proofs.G24.CoarseCap
import LegendreP2.Proofs.G24.TagSetup

/-! S9 PROOF sections 5 and 6. Rational acceptance tests for both low-row families. -/
namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

def TagCell.charge (c : TagCell) (r : BandRow) : ℚ :=
  if c.M = 30 ∧ 16384 ≤ c.T then c.coarseCharge r 16384
  else c.primeCharge r c.T + c.quotientCharge r

theorem TagCell.charge_bound (c : TagCell) (r : BandRow) :
    c.primeCharge r c.T + c.quotientCharge r ≤ c.charge r := by
  unfold TagCell.charge
  split
  next h => exact c.coarse_bound r 16384 (by decide) h.2
  next => exact le_rfl

def TagCell.Paid (c : TagCell) (r : BandRow) (b : ℚ) : Prop :=
  c.charge r * (r.tau*c.hi) ≤ (1-r.delta)*(2*(c.minN:ℚ))*b

instance (c : TagCell) (r : BandRow) (b : ℚ) : Decidable (c.Paid r b) := by
  unfold TagCell.Paid
  infer_instance

def tagRowPaid (pair : LowRow × List TagCell) : Bool :=
  match pair.1.method with
  | .hybrid => true
  | .allTags _ _ _ b => pair.2.all fun c => decide (c.Paid pair.1.band b)

def tagPaymentsOK : Bool := tagRowPlans.all tagRowPaid

end LegendreP2.Proofs.G24
