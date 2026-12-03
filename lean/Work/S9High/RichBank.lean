import PairAll
import S9High.Rich32Cell80
import S9High.Rich38Cell120
namespace S9RichCert
open LegendreP2.Proofs.H25
def entries (pe : LegendreInputs.PrimeEstimates) : List S9Pairs.All.Entry := [
  ⟨31, 80, Row32Cell80.paid pe⟩,
  ⟨37, 120, Row38Cell120.paid pe⟩]
def batch (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) : PaidBatch i :=
  PaidBatch.ofList ((entries pe).filter (fun e => decide (e.i = i))) S9Pairs.All.Entry.j (by
    intro e he
    have eq : e.i = i := of_decide_eq_true (List.mem_filter.mp he).2
    cases eq
    exact e.certified)
#print axioms batch
end S9RichCert
