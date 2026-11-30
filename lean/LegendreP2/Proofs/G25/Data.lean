import LegendreP2.Proofs.G25.DataTable

/-! S9 §5. Each low row has one fixed, decoded negative receipt.
The multiplicative q-local price is indexed by exactly the recorded cell. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

def frozenReceipt (i : Fin 38) : NegativeReceipt :=
  (packedRow i).receipt (frozenRow i).band

theorem frozen_structure (i : Fin 38)
    (hc : (frozenReceipt i).check (frozenRow i).band = true)
    (b : OuterBlock) (hb : b ∈ (frozenReceipt i).blocks) :
    (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
    stepsFit b.lo b.steps b.hi = true :=
  (packedRow i).structure_of_check _ hc b hb

end LegendreP2.Proofs.G25
