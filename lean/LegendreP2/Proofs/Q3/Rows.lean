import LegendreP2.Final.K1Rows

/-! Q3 · Indexing of K1 rows 0–5 (`Final.k1S8Rows`, `[339,565]`) and their Lean
positive receipts (`Final.k1Entries`, K1 `k1_lean_positive.tsv`), as used by the
root, marked and bad-square modules of this directory. -/
namespace LegendreP2.Proofs.Q3
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final

theorem k1S8Rows_length : k1S8Rows.length = 6 := by decide
theorem k1Entries_length : k1Entries.length = 6 := by decide

/-- Row `j` of `k1S8Rows`. -/
def row (j : Fin 6) : BandRow := k1S8Rows.get (j.cast k1S8Rows_length.symm)

/-- The receipt of entry `j` of `k1Entries`. -/
def receipt (j : Fin 6) : PositiveReceipt := (k1Entries.get (j.cast k1Entries_length.symm)).receipt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Each receipt pays the grant of its row. -/
theorem receiptChecks : ∀ j : Fin 6, (receipt j).check (row j) = true := by
  decide +kernel

theorem mem_rows {r : BandRow} (hr : r ∈ k1S8Rows) : ∃ j : Fin 6, row j = r := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  exact ⟨i.cast k1S8Rows_length, rfl⟩

end LegendreP2.Proofs.Q3
