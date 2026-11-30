import LegendreP2.Proofs.H27b.TailWindow
import LegendreP2.Proofs.H27b.RootData8
import LegendreP2.Proofs.H27b.RootFees
import LegendreP2.Proofs.H27b.BasePaid
import LegendreP2.Proofs.H27b.TailMarkedFee

/-! S5 U1a, [950,∞). Sum the true root-shell errors and discharge the
row replay. The marked-block tariff comparison is for the U1b replay. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Proofs.G27 LegendreP2.Skeleton
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem unboundedK : (s5Grid 8).deduct.all (fun c => (rootBook8 c).halfK == 0) = true :=
  by decide +kernel

theorem rootError8 (pe : LegendreInputs.PrimeEstimates) :
    S5RootError 8 (rootModel 8 rootBook8) := by
  apply rootError_sum 8 rootBook8 (Tail.fee false) _ (by decide +kernel)
  intro c hm n hn hc
  have k : (rootBook8 c).halfK = 0 := beq_iff_eq.mp (List.all_eq_true.mp unboundedK c hm)
  let r := s5Row 8
  have h := Tail.cell_budget pe false c hm n hn hc (axisPrimes (r.cut n c.lo) (r.cut n c.hi))
    (fun _ hp => hp)
  change rootShell _ n c (rootChosenK _ n c) ≤ _
  have scale : (0.10331 : ℝ) = 10331 / 100000 := by norm_num
  simpa only [rootChosenK,k,ite_true,rootShell,Tail.amplitude,Bool.false_eq_true,ite_false,
    Rat.cast_sub,BandRow.kernel,Greaves.W,scale,r] using h

theorem rootReplay8 (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (f : FourierAPI)
    (_tail : TailControl) : S5RootReplay 8 :=
  ⟨rootModel 8 rootBook8, rootBasePaid 8 _ (fun _ => rfl) pe rs,
    rootCells8 pe rs f, rootMain8 pe, rootError8 pe⟩

#print axioms rootReplay8
end LegendreP2.Proofs.H27b
