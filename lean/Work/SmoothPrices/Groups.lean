import SmoothPrices.OddPrice
import SmoothPrices.LedgerCore
namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 Q7
noncomputable section
set_option maxHeartbeats 0

structure Context (r : BandRow) (h : ℚ) : Prop where
  row : rowOK r h
  adm : r.Admissible
  deg : r.DegreeOK
  band : Scope r
  shape : stretch r=envelope
  lo : ellLo envelope ≤ ellLo r

theorem Context.geometry {r : BandRow} {h : ℚ} (ctx : Context r h) :
    OnRow r fun n=>(r.kernel n).Valid :=
  fun n hn hc=>(G21.band_geometry r n hn hc ctx.adm ctx.deg).1
theorem Context.delta {r : BandRow} {h : ℚ} (ctx : Context r h) :
    0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 :=
  ⟨(Rat.cast_pos.mpr ctx.row.2.2.2.1).le,by simpa using (Rat.cast_le (K:=ℝ)).mpr ctx.row.2.2.2.2⟩

def SquareSteps (r : BandRow) (j : BlockJob) (B : PairBlock) (rad : ℚ) (v : Rates) : Bool :=
  j.block.steps.all fun s => squareCellOK r s rad B.cut && decide
    (B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1 ∧ 0 ≤ s.lo ∧
      oddAmplitude r s.lo*(v.main+v.err)+B.claim ≤ s.height)

theorem squareGroup (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (ctx : Context r h)
    (j : BlockJob) (B : PairBlock) (rad I : ℚ) (v : Rates)
    (hck : B.check envelope 565=true) (kind : B.kind=.square rad v.g v.d I)
    (gl : ∀x:ℝ,((ellLo envelope:ℚ):ℝ) ≤ x → (v.g:ℝ)*x+v.d ≤
      gram (gramSupport (Real.exp (rad*x)) (Real.exp (B.cut*x))))
    (model : j.model=.square rad B.cut 1) (rv : v.ok (r.tau*r.lo) (r.tau*h)) (phase : v.phase=0)
    (steps : SquareSteps r j B rad v=true) : ∀s∈j.block.steps,PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨a,b,s0,pay⟩ := of_decide_eq_true bk
  apply squareCell_price H25.squareAPI r j s rad B.cut model geo ctx.geometry ctx.delta
  apply squareTariff (r:=r) pe ctx.band (by simpa only [ctx.shape] using hck) rad v.g v.d I kind
    (by simpa only [ctx.shape] using gl) ctx.geometry s (s.height-B.claim) ⟨a,b⟩
  · exact squareMain ctx.row v rv phase s _ ctx.geometry s0 (by linarith only [pay])
      (fun x hx=>gl x ((Rat.cast_le.mpr ctx.lo).trans hx))
  · linarith

def OddSteps (r : BandRow) (j : BlockJob) (B : PairBlock) (lev cut c : ℚ) : Bool :=
  j.block.steps.all fun s => oddCellOK r s lev cut && decide (B.pq.t ≤ s.lo ∧ s.hi ≤ B.pq.t1 ∧
    0 ≤ s.lo ∧ oddAmplitude r s.lo*Odd.mainPrice lev cut c+B.claim ≤ s.height)
theorem oddGroup (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (ctx : Context r h)
    (j : BlockJob) (B : PairBlock) (lev cut c : ℚ) (hck : B.check envelope 565=true)
    (kind : B.kind=.odd) (endp : B.cut=min cut (lev/3)) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 261/20 ≤ r.tau*r.lo*cut)
    (nonneg : 0 ≤ Odd.mainPrice lev cut c) (steps : OddSteps r j B lev cut c=true) :
    ∀s∈j.block.steps,PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨a,b,s0,pay⟩ := of_decide_eq_true bk
  apply oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo ctx.geometry ctx.delta
  apply oddTariff (r:=r) pe ctx.band (by simpa only [ctx.shape] using hck) kind lev cut endp s (s.height-B.claim) ⟨a,b⟩
  · exact oddMainBill pe ctx.row ctx.adm ctx.geometry s lev cut c _ cut0 large quote s0 nonneg (by linarith only [pay])
  · linarith

theorem oddFree (pe : LegendreInputs.PrimeEstimates) {r : BandRow} {h : ℚ} (ctx : Context r h)
    (j : BlockJob) (lev cut c : ℚ) (small : min cut (lev/3) ≤ r.a) (model : j.model=.oddTree lev cut 463181)
    (quote : K1Next.Wide.OddFees.query (lev/cut) c) (cut0 : 0<cut) (large : 261/20 ≤ r.tau*r.lo*cut)
    (nonneg : 0 ≤ Odd.mainPrice lev cut c) (steps : j.block.steps.all (fun s=>oddCellOK r s lev cut && decide
      (0 ≤ s.lo ∧ oddAmplitude r s.lo*Odd.mainPrice lev cut c ≤ s.height))=true) :
    ∀s∈j.block.steps,PrimeHeightJob r j s := by
  intro s hs
  obtain ⟨geo,bk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp steps s hs)
  obtain ⟨s0,pay⟩ := of_decide_eq_true bk
  exact oddCell_price LegendreP2.Assembly.rosserAPI H25.squareAPI r j s lev cut model geo ctx.geometry ctx.delta
    (oddNoPair s lev cut ctx.geometry small (oddMainBill pe ctx.row ctx.adm ctx.geometry s lev cut c _
      cut0 large quote s0 nonneg pay))
#print axioms squareGroup
#print axioms oddGroup
#print axioms oddFree
end
end K1Next.SmoothPrices
