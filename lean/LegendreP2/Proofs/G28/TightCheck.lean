import LegendreP2.Proofs.G28.TightData

/-! S7 EXTENSION_PROOF §4, [339,340]. Verify coverage, model compatibility,
nonnegative oscillations, endpoint errors, Taylor bounds and the full Abel
budget with the frozen skeleton checker. -/
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tightPlan_amount : tightPlan.receipt.amount =
    75736586368503372859638375629 / 25000000000000000000000000000 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tightPlan_check : tightPlan.check tightRow = true := by
  simp only [OuterPlan.check, NegativeReceipt.check, Bool.and_eq_true, decide_eq_true_eq,
    tightPlan_amount]
  exact ⟨⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩, by decide +kernel⟩

#print axioms tightPlan_amount
#print axioms tightPlan_check

end LegendreP2.Proofs.G28
