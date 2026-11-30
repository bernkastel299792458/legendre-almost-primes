import LegendreP2.Proofs.G27.SlabChargeCert
import LegendreP2.Proofs.G27.MarkedShellCounts

/-! S7 [339,340], finite Fourier budgets. Define the two six-term checks
and certify one full root box and the short terminal marked box. -/
namespace LegendreP2.Proofs.G27.SlabRows

def checkRoot (i : Fin 34) := SlabCert.check
  ((13/25)*rootBlockHi i) (rootBlockTotal i-(13/25)*rootBlockHi i)
  (tightRow.U-tightRow.V) (rootCountRate i) (rootCountRate i) 1 (rootFourierK i) (tightRootFee i)

def checkMarked (i : Fin 15) := SlabCert.check
  ((13/25)*markedBlockHi i) (markedBlockTotal i-(13/25)*markedBlockHi i)
  (markedWeight (markedBlockHi i)) (markedCountRate i) 1 (if i.val=14 then 1 else 3)
  (markedFourierK i) (tightMarkedFee i)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem root0 : checkRoot 0 = true := by decide +kernel
theorem marked14 : checkMarked 14 = true := by decide +kernel

end LegendreP2.Proofs.G27.SlabRows
