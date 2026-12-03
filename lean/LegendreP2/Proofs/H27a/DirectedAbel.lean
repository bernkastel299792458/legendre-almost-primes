import LegendreP2.Proofs.H27a.SignedAbel
import LegendreP2.Proofs.H27a.SmallKnots

/-! S8 §3. Instantiate signed Abel summation with the finite Mertens
enclosures for the first twenty marked rows. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

private def knots : SignedKnots := ⟨smallLogLo,smallLogHi,smallLogBound⟩

def directedLower := knots.directedLower

theorem markedColumnDirected (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (p : PositiveReceipt)
    (cs : List PrimeCell) (hadm : r.Admissible) (ha : 9/2 ≤ r.a*(r.tau*r.lo))
    (hf : Fits r.a r.b cs = true)
    (hprice : p.marked ≤ directedLower (r.tau*r.lo) (r.tau*(r.hi.getD 0)) r.a 0 cs)
    (haxis : OnRow r (fun n => AxisLower r n r.a cs)) : MarkedJob r p :=
  knots.markedColumnDirected pe r p cs hadm ha hf hprice haxis

end LegendreP2.Proofs.H27a
