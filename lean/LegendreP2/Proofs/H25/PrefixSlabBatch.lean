import LegendreP2.Proofs.H25.PrefixSlabs
import LegendreP2.Proofs.H25.Registry

/-! S9 §5, L9. Register whole prime-prefix subdivision proofs on the
actual frozen indices, using the same table bank as the unsplit receipts. -/
namespace LegendreP2.Proofs.H25

def prefixSlabBatch (i : Fin 38) (xs : List (ℕ × PrefixSlab))
    (ok : xs.all (fun x => prefixSlabAt Prefix.lookupTable i x.1 x.2) = true) : PaidBatch i :=
  PaidBatch.ofList xs Prod.fst fun x hx =>
    paidIndex_intro (prefixSlabAt_sound Prefix.lookupTable i x.1 x.2 (List.all_eq_true.mp ok x hx))

end LegendreP2.Proofs.H25
