import SmoothPrices.Groups
import SmoothPrices.PointPrice
import SmoothPrices.Absolute
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs Q7 G28
noncomputable section
set_option maxHeartbeats 0

theorem absEntry (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {hi : ℚ} (ctx : Context r hi)
    (j : BlockJob) (s : AbelStep) (B : PairBlock) (rad I : ℚ) (v : Rates) (w : Radius)
    (hck : B.check envelope 565=true) (kind : B.kind=.square rad v.g v.d I)
    (gl : ∀x:ℝ,((ellLo envelope:ℚ):ℝ) ≤ x → (v.g:ℝ)*x+v.d ≤
      gram (gramSupport (Real.exp (rad*x)) (Real.exp (B.cut*x))))
    (model : j.model=.pointwise) (rw : w.ok r hi s.hi) (rv : v.ok (r.tau*r.lo) (r.tau*hi))
    (rho : w.g=rad) (off : w.off=0)
    (terms : squareCellOK r s rad B.cut=true ∧ B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1 ∧ 0 ≤ s.lo ∧
      w.F^2*phaseConst w.K w.N/(4*r.delta*(1-r.delta)) ≤ v.phase ∧
      oddAmplitude r s.lo*(v.main+v.err)+B.claim ≤ s.height) :
    PrimeHeightJob r j s := by
  obtain ⟨geo,sub0,sub1,s0,ph,pay⟩:=terms
  apply absPaid j s rad B.cut (s.height-B.claim) B.claim model geo ctx.geometry ctx.delta
  · exact absMain ctx.row w v s _ rho off rw rv ph (fun x hx=>gl x ((Rat.cast_le.mpr ctx.lo).trans hx))
      ctx.geometry s0 (by linarith only [pay])
  · intro n hn hc q hq lower
    have virtual := ctx.band n hc
    rw [ctx.shape] at virtual
    obtain ⟨p,upp⟩ := G22.mem_primesLT_iff.mp hq
    have f := facts ctx.row hn hc
    have lt := upp.trans_le (Q7.cut_mono r n f.base sub1)
    have lb := (Q7.cut_mono r n f.base sub0).trans lower
    have hh : B.check (stretch r) 565=true := by simpa only [ctx.shape] using hck
    have gg : ∀x:ℝ,((ellLo (stretch r):ℚ):ℝ) ≤ x → (v.g:ℝ)*x+v.d ≤
        gram (gramSupport (Real.exp (rad*x)) (Real.exp (B.cut*x))) := by simpa only [ctx.shape] using gl
    exact squarePairs_le pe hh rad v.g v.d I kind gg hn (ctx.band n hc) (ctx.geometry n hn hc) q p lb lt
  · exact fun n hn hc=>(G21.band_geometry r n hn hc ctx.adm ctx.deg).2.2.le
  · linarith
#print axioms absEntry
end
end K1Next.SmoothPrices
