import LegendreP2.Proofs.H28.FreqTree468
import LegendreP2.Proofs.H28.FreqCover
import OddFinal
namespace K1Next.Wide.Tiles
open LegendreP2.Skeleton LegendreP2.Proofs G28 H28 Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
structure Tile where
  data : OddIntervalData
  price : OddSpectrum
def geometry (r : BandRow) (job : BlockJob) (lev cut : ℚ) (t : Tile) : Bool :=
  decide (job.model=.oddTree lev cut 463181) && t.data.localCheck r job.block lev t.price
def fees (t : Tile) : Bool :=
  (checkDensity t.data && checkOddInterval t.data t.price) &&
    (wholeFeeCheck t.data t.price false && wholeFeeCheck t.data t.price true)
def momentCheck {k : ℕ} (d : OddIntervalData) (c : MomentCertificate k) : Bool :=
  decide (d.flat=(c.cap .flat:ℚ)/feeScale ∧ d.inverse=(c.cap .invRoot:ℚ)/feeScale ∧
    d.fourth=(c.cap .fourthRoot:ℚ)/feeScale)
def moments (t : Tile) : Bool :=
  match certifiedOrder468 t.price.order with
  | some c => momentCheck t.data c
  | none => false
theorem momentSound (t : Tile) (h : moments t=true) :
    ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ) := by
  unfold moments at h
  cases order : certifiedOrder468 t.price.order with
  | none => simp [order] at h
  | some c =>
    simp only [order] at h
    obtain ⟨a,b,d⟩ := of_decide_eq_true h
    intro p
    have eq : t.data.moment p = (c.cap p:ℚ)/feeScale := by cases p <;> assumption
    simpa only [eq,Rat.cast_div,Rat.cast_natCast] using c.bound p
theorem atWindow (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (deg : r.DegreeOK)
    (job : BlockJob) (lev cut : ℚ) (t : Tile) (g : geometry r job lev cut t=true)
    (f : fees t=true) (m : ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ))
    (n : ℕ) (hn : 1≤n) (hc : r.Contains (logX n)) (lo : (t.data.loL:ℝ)≤logX n) (hi : logX n≤(t.data.hiL:ℝ)) :
    job.model.paysOscillation r n job.block := by
  obtain ⟨model,frame⟩ := Bool.and_eq_true_iff.mp g
  simp only [fees,Bool.and_eq_true] at f
  exact checkedOddAt r job lev cut t.price t.data pe rosser fourier ha deg (of_decide_eq_true model) frame f.1.1 f.1.2 f.2.1 f.2.2 m n hn hc lo hi
theorem fromList (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible) (deg : r.DegreeOK)
    (job : BlockJob) (lev cut h : ℚ) (tiles : List Tile) (top : r.hi=some h)
    (cover : coversSlabs (fun t:Tile=>t.data.loL) (fun t=>t.data.hiL) r.lo h tiles=true)
    (checked : ∀ t∈tiles,geometry r job lev cut t=true ∧ fees t=true ∧
      ∀ p, ∑ k∈Icc 1 t.price.order, gridTerm p t.price.order k ≤ (t.data.moment p:ℝ)) :
    OscillationJob r job := by
  refine boundedRowOfSlabs r (fun n=>job.model.paysOscillation r n job.block) (fun t:Tile=>t.data.loL) (fun t=>t.data.hiL) tiles h top cover ?_
  intro t ht
  obtain ⟨g,f,m⟩ := checked t ht
  exact atWindow pe r ha deg job lev cut t g f m
#print axioms fromList
end
end K1Next.Wide.Tiles

