import LegendreP2.Proofs.G27.BadCheck

/-! U1c, S5 ASSEMBLY §§1,4. All nine frozen bad-square caps, including
the terminal ray, paid by the quadratic branch of W3. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem s5BadChecks : s5Rows.all (fun r => decide (BadCheck r (s5Positive r))) = true := by
  decide +kernel

set_option linter.unusedVariables false in
theorem s5BadPrices (sq : SelbergAPI) (tail : TailControl) (r : BandRow) (hr : r ∈ s5Rows) :
    BadSquareJob r (s5Positive r) := by
  exact badCheck_sound sq r (s5Positive r) (of_decide_eq_true (List.all_eq_true.mp s5BadChecks r hr))

#print axioms s5BadChecks
#print axioms s5BadPrices

end LegendreP2.Proofs.G27
