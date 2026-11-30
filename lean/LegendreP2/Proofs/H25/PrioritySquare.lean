import LegendreP2.Proofs.H25.Registry
import LegendreP2.Proofs.H25.WheelSquareAPI
import LegendreP2.Proofs.G25.FixedSquare

/-! S9 §5. Preserve the sixteen G25 fixed-square payments independently
of the optional larger support certificates on row nineteen. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def historicalSquare19 : PaidBatch 18 where
  indices := Finset.Icc 21 36
  paid j hj := by
    intro c hc n hn hwin
    exact fixed46Square_paid lowTableChecks G21.band_geometry verifiedDegree squareAPI
      (Finset.mem_Icc.mp hj) hc n hn hwin

end LegendreP2.Proofs.H25
