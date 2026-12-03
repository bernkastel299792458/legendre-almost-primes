import SmoothPrices.Groups
import SmoothPrices.PointGroups
import S8.S8RawGeometry

namespace ClosedCusp.LocalHeight
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 Q7 K1Next.SmoothPrices
noncomputable section
set_option maxHeartbeats 0

structure Context (r : BandRow) (h : ℚ) : Prop where
  row : rowOK r h
  adm : r.Admissible
  deg : r.DegreeOK

theorem Context.geometry {r : BandRow} {h : ℚ} (x : Context r h) :
    OnRow r fun n=>(r.kernel n).Valid := fun n hn hc=>(G21.band_geometry r n hn hc x.adm x.deg).1

theorem Context.delta {r : BandRow} {h : ℚ} (x : Context r h) :
    0≤(r.delta:ℝ) ∧ (r.delta:ℝ)≤1/2 :=
  ⟨(Rat.cast_pos.mpr x.row.2.2.2.1).le,by simpa using (Rat.cast_le (K:=ℝ)).mpr x.row.2.2.2.2⟩

theorem square (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (x : Context r h)
    (j : BlockJob) (B : PairBlock) (rad I : ℚ) (v : Rates)
    (check : B.check r h=true) (kind : B.kind=.square rad v.g v.d I)
    (gl : ∀ y : ℝ, ((ellLo r:ℚ):ℝ)≤y → (v.g:ℝ)*y+v.d ≤
      gram (gramSupport (Real.exp (rad*y)) (Real.exp (B.cut*y))))
    (model : j.model=.square rad B.cut 1) (rv : v.ok (r.tau*r.lo) (r.tau*h)) (phase : v.phase=0)
    (steps : SquareSteps r j B rad v=true) : ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨a,b,s0,pay⟩ := of_decide_eq_true bill
  apply squareCell_price H25.squareAPI r j s rad B.cut model geo x.geometry x.delta
  apply squareTariff_of_pairs pe check rad v.g v.d I kind gl x.geometry s (s.height-B.claim) ⟨a,b⟩
  · exact squareMain x.row v rv phase s _ x.geometry s0 (by linarith only [pay]) gl
  · linarith

theorem odd (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (x : Context r h)
    (j : BlockJob) (B : PairBlock) (lev cut c : ℚ) (check : B.check r h=true)
    (kind : B.kind=.odd) (endp : B.cut=min cut (lev/3)) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 261/20≤r.tau*r.lo*cut)
    (nonneg : 0≤Odd.mainPrice lev cut c) (steps : OddSteps r j B lev cut c=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨a,b,s0,pay⟩ := of_decide_eq_true bill
  apply oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo x.geometry x.delta
  apply oddTariff_of_pairs pe check kind lev cut endp s (s.height-B.claim) ⟨a,b⟩
  · exact oddMainBill pe x.row x.adm x.geometry s lev cut c _ cut0 large quote s0 nonneg (by linarith only [pay])
  · linarith

theorem freeOdd (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (x : Context r h)
    (j : BlockJob) (lev cut c : ℚ) (small : min cut (lev/3)≤r.a) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 261/20≤r.tau*r.lo*cut)
    (nonneg : 0≤Odd.mainPrice lev cut c) (steps : j.block.steps.all (fun s=>oddCellOK r s lev cut && decide
      (0 ≤ s.lo ∧ oddAmplitude r s.lo*Odd.mainPrice lev cut c ≤ s.height))=true) :
    ∀ s∈j.block.steps, PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bill⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨s0,pay⟩ := of_decide_eq_true bill
  exact oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo x.geometry x.delta
    (oddNoPair s lev cut x.geometry small (oddMainBill pe x.row x.adm x.geometry s lev cut c _
      cut0 large quote s0 nonneg pay))

theorem absolute (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (ctx : Context r h)
    (j : BlockJob) (s : AbelStep) (B : PairBlock) (rad I : ℚ) (v : Rates) (w : Radius)
    (check : B.check r h=true) (kind : B.kind=.square rad v.g v.d I)
    (gl : ∀ y : ℝ, ((ellLo r:ℚ):ℝ) ≤ y → (v.g:ℝ)*y+v.d ≤
      gram (gramSupport (Real.exp (rad*y)) (Real.exp (B.cut*y))))
    (model : j.model=.pointwise) (rw : w.ok r h s.hi) (rv : v.ok (r.tau*r.lo) (r.tau*h))
    (rho : w.g=rad) (off : w.off=0)
    (terms : squareCellOK r s rad B.cut=true ∧ B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1 ∧ 0 ≤ s.lo ∧
      w.F^2*phaseConst w.K w.N/(4*r.delta*(1-r.delta)) ≤ v.phase ∧
      oddAmplitude r s.lo*(v.main+v.err)+B.claim ≤ s.height) : PrimeHeightJob r j s := by
  obtain ⟨geo,sub0,sub1,s0,ph,pay⟩ := terms
  apply absPaid j s rad B.cut (s.height-B.claim) B.claim model geo ctx.geometry ctx.delta
  · exact absMain ctx.row w v s _ rho off rw rv ph gl ctx.geometry s0 (by linarith only [pay])
  · intro n hn hc q hq lower
    obtain ⟨prime,upper⟩ := G22.mem_primesLT_iff.mp hq
    have f := facts ctx.row hn hc
    exact squarePairs_le pe check rad v.g v.d I kind gl hn hc (ctx.geometry n hn hc) q prime
      ((Q7.cut_mono r n f.base sub0).trans lower) (upper.trans_le (Q7.cut_mono r n f.base sub1))
  · exact fun n hn hc=>(G21.band_geometry r n hn hc ctx.adm ctx.deg).2.2.le
  · linarith

#print axioms absolute
#print axioms square
#print axioms odd
#print axioms freeOdd
end
end ClosedCusp.LocalHeight
