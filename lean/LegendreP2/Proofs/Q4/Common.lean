import LegendreP2.Final.K1Rows

/-! Q4 · shared definitions for the negative registrations of the K1 rows (tasks/Q4_k1neg).

Row-generic helpers: the frozen plans of every upper-group row use the same rounding unit
10⁻¹⁸ for heights, endpoint errors, logarithm caps and block oscillations (the format of G28's
`priorityStep`), and `k1Row i` names the `i`-th row of `LegendreP2.Final.k1Rows`. -/

namespace LegendreP2.Proofs.Q4
open LegendreP2.Skeleton

def q4Scaled (k : ℕ) : ℚ := (k : ℚ) / 10^18

def q4Step (lo hi : ℚ) (height err logUpper : ℕ) : AbelStep :=
  ⟨lo, hi, q4Scaled height, q4Scaled err, q4Scaled logUpper⟩

/-- The `i`-th K1 row (`0 ≤ i < 9`); out of range gives a dummy row. -/
def k1Row (i : ℕ) : BandRow := (LegendreP2.Final.k1Rows[i]?).getD ⟨0, none, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem k1Row_mem (i : ℕ) (h : i < 9) : k1Row i ∈ LegendreP2.Final.k1Rows := by
  have hl := LegendreP2.Final.k1Rows_length
  unfold k1Row
  rw [List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

end LegendreP2.Proofs.Q4
