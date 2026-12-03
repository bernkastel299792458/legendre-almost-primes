import LegendreP2.Proofs.Q3.Rows
import LegendreP2.Proofs.G27.BadCheck

/-! Q3 · Bad-square column of K1 rows 0–5 (S1 WEIGHTS §3, the W3 quadratic price;
same checker as G27's `middleBadSuffix` for the S8 row `[325,339]`). -/
namespace LegendreP2.Proofs.Q3
open LegendreP2.Skeleton LegendreP2.Proofs.G27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem badTests : ∀ j : Fin 6, BadCheck (row j) (receipt j) := by
  decide +kernel

theorem bads (sq : SelbergAPI) (j : Fin 6) : BadSquareJob (row j) (receipt j) :=
  badCheck_sound sq _ _ (badTests j)

#print axioms bads
end LegendreP2.Proofs.Q3
