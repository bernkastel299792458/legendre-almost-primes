import LegendreP2.Proofs.G28.PriorityCommon

namespace ClosedCusp.S8RowBasis
open LegendreP2.Skeleton LegendreP2.Proofs G28

def rowAt (i : Fin 54) : BandRow := s8Rows[i.val]'(by
  have len : s8Rows.length=54 := by decide +kernel
  rw [len]
  exact i.isLt)

/-- Pointwise height receipts depend only on the row, the step and the pointwise model. -/
def point (r : BandRow) : BlockJob := ⟨⟨r.b,r.U,.absoluteSquare,[],0⟩,.pointwise⟩
end ClosedCusp.S8RowBasis
