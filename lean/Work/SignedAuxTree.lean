import SmoothPrices.S8SignedRangeBase

namespace ClosedCusp.SignedAuxTree
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25 K2.PhaseSquareA MovingRadius
set_option maxHeartbeats 0

def verify (test : SignedRangeCell.SmallTest) : MovingMix.Tree → BandRow → ℚ → AbelStep → Bool
  | .leaf w,r,H,e => SignedRangeCell.checkWith test w r H e
  | .split a b,r,H,e =>
    let m:=(r.lo+H)/2
    verify test a (restrictWindow r r.lo m) m e && verify test b (restrictWindow r m H) H e

theorem treeSound (test : SignedRangeCell.SmallTest) (oracle : SignedRangeCell.Proves test) (pe : LegendreInputs.PrimeEstimates) (t : MovingMix.Tree) {r : BandRow} {e : AbelStep} {H : ℚ}
    (hh : r.hi=some H) (ok : verify test t r H e=true) (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (hk : (r.kernel n).Valid) (domain : ∀ q, InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r H with
  | leaf w => exact SignedRangeCell.cellWith test oracle pe w r H e hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [verify,Bool.and_eq_true] at ok
    let m:=(r.lo+H)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r:=restrictWindow r r.lo m) rfl ok.1 ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r:=restrictWindow r m H) rfl ok.2 ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 H (by simp [hh])⟩ hk domain

theorem treeJob (test : SignedRangeCell.SmallTest) (oracle : SignedRangeCell.Proves test) (pe : LegendreInputs.PrimeEstimates) (t : MovingMix.Tree) (r : BandRow) (j : BlockJob)
    (e : AbelStep) (H : ℚ) (hh : r.hi=some H) (point : j.model=.pointwise)
    (geo : r.Admissible) (degree : r.DegreeOK) (lo : r.a ≤ e.lo) (up : e.hi ≤ r.U)
    (ok : verify test t r H e=true) : PrimeHeightJob r j e := by
  intro n hn hc q hq hs
  have hk := (G21.band_geometry r n hn hc geo degree).1
  have paid := treeSound test oracle pe t hh ok n hn hc hk (by
    intro v hp
    have a : r.cut n r.a ≤ r.cut n e.lo := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast lo)
    have b : r.cut n e.hi ≤ r.cut n r.U := Real.rpow_le_rpow_of_exponent_le hk.base.le (by exact_mod_cast up)
    exact ⟨a.trans hp.2,((G22.mem_primesLT_iff.mp hp.1).2).trans_le b⟩)
  rw [point]
  simpa only [OuterKernel.remainderAt,add_zero] using paid q hq hs

#print axioms treeJob
end ClosedCusp.SignedAuxTree
