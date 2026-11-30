import LegendreP2.Proofs.G25.HybridGrant
import LegendreP2.Proofs.G25.LowOuter

/-! S9 §§2,5. The four outstanding G25 families, restricted to the rows
starting at the chosen seam. All row numbers here are zero-based. -/
namespace LegendreP2.Assembly
open LegendreP2.Skeleton LegendreP2.Proofs.G25

/-- Hybrid rows begin at row 31. For seams up to that row this reindexing
is definitionally the identity on `Fin 7`. -/
def hybridIndex (first : Fin 38) (j : Fin (7 - (first.val - 31))) : Fin 7 :=
  ⟨j.val + (first.val - 31), by have := j.isLt; omega⟩

structure LowRemaining (first : Fin 38) : Prop where
  root : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .root
  marked : ∀ j, LegendreInputs.PrimeEstimates → RosserAPI → ColumnJob (hybridIndex first j) .marked
  wheels : ∀ i : Fin 38, first.val ≤ i.val →
    (type_of% wheelMask_bound) → (type_of% wheelLP_bound) →
    (type_of% wheelCap_sound) → RemainingWheelJobs i
  squares : ∀ i : Fin 38, first.val ≤ i.val →
    LegendreInputs.PrimeEstimates → SelbergAPI → RemainingSquareJobs i

-- With the present seam the two L7 field types reduce to the original G25 types.
example (h : LowRemaining 16) : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI →
    ColumnJob i .root := h.root
example (h : LowRemaining 16) : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI →
    ColumnJob i .marked := h.marked

end LegendreP2.Assembly
