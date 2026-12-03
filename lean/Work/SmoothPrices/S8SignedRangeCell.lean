import SmoothPrices.S8SignedRangeBase
import AuxGramAnchors
namespace ClosedCusp.SignedRangeCell
open LegendreP2.Skeleton LegendreP2.Proofs H25
abbrev check := checkWith AuxGramAnchors.check

theorem job (pe : LegendreInputs.PrimeEstimates) (w : MovingMix.Cert) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : SignedRangeCell.check w r H e=true) : PrimeHeightJob r j e :=
  jobWith AuxGramAnchors.check (fun h => AuxGramAnchors.sound pe h) pe w r j e H hh point geo degree lo up ok

#print axioms job
end ClosedCusp.SignedRangeCell
