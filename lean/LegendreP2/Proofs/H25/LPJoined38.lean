import LegendreP2.Proofs.H25.Row38
import LegendreP2.Proofs.H25.LPWidthsRow38

/-! S9 §5. Exact complement on the highest row after accepting the 178
shared LP count bounds. Conditional cells are kept out of Row38.known. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def withLP38 (counts : LPCounts lpTable38) : PaidBatch 37 :=
  Row38.known.merge (PaidBatch.ofList lpJobs38 LPWidthJob.index fun w hw =>
    lpWidths38Paid counts w.index (List.mem_map_of_mem hw))

set_option maxRecDepth 100000 in
theorem withLP38_count (counts : LPCounts lpTable38) : (withLP38 counts).indices.card = 258 := by
  change (Row38.known.indices ∪ (lpJobs38.map LPWidthJob.index).toFinset).card = 258
  decide +kernel

theorem receipt38_withLP (pe : LegendreInputs.PrimeEstimates) (counts : LPCounts lpTable38)
    (rest : ∀ j, j < (packedRow 37).codes.length → j ∉ (withLP38 counts).indices → PaidIndex 37 j) :
    FrozenRowReceipt 37 := (withLP38 counts).receipt pe rest

end LegendreP2.Proofs.H25
