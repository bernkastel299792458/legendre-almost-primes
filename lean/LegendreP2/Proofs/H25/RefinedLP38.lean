import LegendreP2.Proofs.H25.LPJoined38
import LegendreP2.Proofs.H25.Refined2310Row38

/-! S9 §5. Compare the unconditional higher-row receipts with the conditional
LP batch on the very same frozen indices. -/
namespace LegendreP2.Proofs.H25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem refined38_le_withLP (counts : LPCounts lpTable38) :
    Refined2310Row38.known.indices ⊆ (withLP38 counts).indices := by
  change Refined2310Row38.known.indices ⊆ Row38.known.indices ∪ (lpJobs38.map LPWidthJob.index).toFinset
  decide +kernel

theorem remainingLP38_count (counts : LPCounts lpTable38) :
    ((withLP38 counts).indices \ Refined2310Row38.known.indices).card = 76 := by
  rw [Finset.card_sdiff_of_subset (refined38_le_withLP counts), withLP38_count, Refined2310Row38.count]

end LegendreP2.Proofs.H25
