import S9High.Side6000Part000
import S9High.Side6000Part001
import S9High.Side6000Part002
namespace S9Signed.Side6000To16000
open LegendreP2 LegendreP2.Primes LegendreP2.Proofs.G25
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

private theorem initial : Side6000Part000.a.State := by
  refine ⟨?_,GridPoint.logsOK_sound (by decide +kernel),by decide⟩
  change fixedBlock gridScale 1510 bridgeMask 0 6000 = _
  refine (bridgeSum_eq _ _ _ (by decide)).symm.trans ?_
  decide +kernel
theorem error_bound (x : ℝ) (hx : 6000 ≤ x) (hy : x ≤ 16000) :
    ((1/5000):ℝ) ≤ LegendreInputs.Hleft x - Real.log (Real.log x) - LegendreInputs.mertensConstant ∧
    LegendreInputs.Hleft x - Real.log (Real.log x) - LegendreInputs.mertensConstant ≤ ((23/10000):ℝ) := by
  have h0 := Side6000Part000.valid
  have h1 := join h0 Side6000Part001.valid
  have h2 := join h1 Side6000Part002.valid
  have k := (h2 initial).2 x hx hy
  simpa [hleft_eq_F8 x (by linarith : 0 ≤ x), LegendreInputs.mertensConstant, LegendreP2.mertensConstant] using k
#print axioms error_bound
end S9Signed.Side6000To16000
