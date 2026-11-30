import LegendreP2.Proofs.G25.Data

/-! S9 §5. Exact kernel checks for the two priority rows. Each check includes
the full chain of cells, all height jumps, log increments and the final error. -/
namespace LegendreP2.Proofs.G25

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem frozen_check19 : (frozenReceipt 18).check (frozenRow 18).band = true := by
  decide +kernel

theorem frozen_check32 : (frozenReceipt 31).check (frozenRow 31).band = true := by
  decide +kernel

end LegendreP2.Proofs.G25
