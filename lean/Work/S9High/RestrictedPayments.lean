import S9High.Restricted27Cell11
import PairAll

namespace S9RestrictedCert
open LegendreP2.Proofs.H25

def entries : List S9Pairs.All.Entry := [
  ⟨26, 11, Row27Cell11.paid⟩]

def batch (i : Fin 38) : PaidBatch i :=
  PaidBatch.ofList (entries.filter (fun e => decide (e.i = i))) S9Pairs.All.Entry.j (by
    intro e he
    have eq : e.i = i := of_decide_eq_true (List.mem_filter.mp he).2
    cases eq
    exact e.certified)

#print axioms batch
end S9RestrictedCert
