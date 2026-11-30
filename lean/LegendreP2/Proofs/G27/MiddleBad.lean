import LegendreP2.Proofs.G27.BadCheck
import LegendreP2.Proofs.G27.Middle

/-! S1 WEIGHTS §3; S7 EXTENSION_PROOF §4 and S8's last row.
The W3 quadratic price pays the actual bad-square debit on all of these
closed rows, including [339,340]. -/
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

def badSuffixIndex (j : Fin 18) : MiddleIndex := ⟨53+j.val, by
  change 53+j.val < 71
  omega⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem middleBadTests : ∀ j : Fin 18,
    BadCheck (middleRow (badSuffixIndex j)) (middleReceipt (badSuffixIndex j)) := by
  decide +kernel

theorem middleBadSuffix (sq : SelbergAPI) (i : MiddleIndex) (hi : 53 ≤ i.val) : MiddleBad i := by
  have hu : i.val < 71 := i.isLt
  let j : Fin 18 := ⟨i.val - 53, by omega⟩
  have h : badSuffixIndex j = i := Fin.ext (by change 53 + (i.val-53) = i.val; omega)
  exact h ▸ badCheck_sound sq _ _ (middleBadTests j)

theorem tightBad (sq : SelbergAPI) : MiddleBad ⟨54, by decide⟩ :=
  middleBadSuffix sq _ (by decide)

end LegendreP2.Proofs.G27
