import LegendreP2.Proofs.Q3.Root0
import LegendreP2.Proofs.Q3.Root1
import LegendreP2.Proofs.Q3.Root2
import LegendreP2.Proofs.Q3.Root3
import LegendreP2.Proofs.Q3.Root4
import LegendreP2.Proofs.Q3.Root5
import LegendreP2.Proofs.Q3.Mark0
import LegendreP2.Proofs.Q3.Mark1
import LegendreP2.Proofs.Q3.Mark2
import LegendreP2.Proofs.Q3.Mark3
import LegendreP2.Proofs.Q3.Mark4
import LegendreP2.Proofs.Q3.Mark5
import LegendreP2.Proofs.Q3.Bad
import LegendreP2.Assembly.Analytic

/-! Q3 · Positive registrations of K1 rows 0–5 (`Final.k1S8Rows`, `[339,565]`).

For each row the receipt is K1's Lean positive receipt `k1Entries[j].receipt`
(root + marked − bad, `k1_lean_positive.tsv`); it pays the row's grant
(`receiptChecks`), and the three columns are proved in `Root{j}` (H27a direct
lower tree on closed subcells, half-log tables `Smooth74 … Smooth112`),
`Mark{j}` (H27a checked marked quotients) and `Bad` (G27 W3 price).

`k1Pos` has exactly the type of the field `Pending.k1Pos` of
`Final/Main.lean`. -/
namespace LegendreP2.Proofs.Q3
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final

theorem rowRegistration (pe : LegendreInputs.PrimeEstimates) (j : Fin 6) :
    PositiveRegistration (row j) (receipt j) := by
  have rs := Assembly.rosserAPI
  have sq := Assembly.selbergAPI
  refine ⟨receiptChecks j, ?_, ?_, bads sq j⟩
  · match j with
    | 0 => exact root0 pe rs sq
    | 1 => exact root1 pe rs sq
    | 2 => exact root2 pe rs sq
    | 3 => exact root3 pe rs sq
    | 4 => exact root4 pe rs sq
    | 5 => exact root5 pe rs sq
  · match j with
    | 0 => exact mark0 pe rs sq
    | 1 => exact mark1 pe rs sq
    | 2 => exact mark2 pe rs sq
    | 3 => exact mark3 pe rs sq
    | 4 => exact mark4 pe rs sq
    | 5 => exact mark5 pe rs sq

/-- Q3 deliverable: the positive column of K1 rows 0–5, unconditionally
(the only hypothesis is the one of `Pending.k1Pos`). -/
theorem k1Pos : LegendreInputs.PrimeEstimates →
    ∀ r ∈ LegendreP2.Final.k1S8Rows, ∃ p : PositiveReceipt, PositiveRegistration r p := by
  intro pe r hr
  obtain ⟨j, rfl⟩ := mem_rows hr
  exact ⟨receipt j, rowRegistration pe j⟩

/-- The statement is literally the type of `Final.Pending.k1Pos`. -/
example : (LegendreInputs.PrimeEstimates →
    ∀ r ∈ k1S8Rows, ∃ p : PositiveReceipt, PositiveRegistration r p) := k1Pos

#print axioms k1Pos
end LegendreP2.Proofs.Q3
