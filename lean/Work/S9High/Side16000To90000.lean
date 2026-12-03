import S9High.Side16000Part000
import S9High.Side16000Part001
import S9High.Side16000Part002
import S9High.Side16000Part003
import S9High.Side16000Part004
import S9High.Side16000Part005
import S9High.Side16000Part006
import S9High.Side16000Part007
namespace S9Signed.Side16000To90000
open LegendreP2 LegendreP2.Primes LegendreP2.Proofs.G25
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

private theorem initial : Side16000Part000.a.State := by
  refine ⟨?_,GridPoint.logsOK_sound (by decide +kernel),by decide⟩
  change fixedBlock gridScale 1510 bridgeMask 0 16000 = _
  refine (bridgeSum_eq _ _ _ (by decide)).symm.trans ?_
  decide +kernel
theorem error_bound (x : ℝ) (hx : 16000 ≤ x) (hy : x ≤ 90000) :
    ((1/20000):ℝ) ≤ LegendreInputs.Hleft x - Real.log (Real.log x) - LegendreInputs.mertensConstant ∧
    LegendreInputs.Hleft x - Real.log (Real.log x) - LegendreInputs.mertensConstant ≤ ((13/10000):ℝ) := by
  have h0 := Side16000Part000.valid
  have h1 := join h0 Side16000Part001.valid
  have h2 := join h1 Side16000Part002.valid
  have h3 := join h2 Side16000Part003.valid
  have h4 := join h3 Side16000Part004.valid
  have h5 := join h4 Side16000Part005.valid
  have h6 := join h5 Side16000Part006.valid
  have h7 := join h6 Side16000Part007.valid
  have k := (h7 initial).2 x hx hy
  simpa [hleft_eq_F8 x (by linarith : 0 ≤ x), LegendreInputs.mertensConstant, LegendreP2.mertensConstant] using k
#print axioms error_bound
end S9Signed.Side16000To90000
