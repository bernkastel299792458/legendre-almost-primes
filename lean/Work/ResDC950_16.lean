import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC950_16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨23,(28729/85440:ℚ),(13/40:ℚ),(7/190:ℚ),(2697/5000:ℚ),.ge⟩,
  ⟨24,(4757/14240:ℚ),(53/160:ℚ),(289/7600:ℚ),(2297/5000:ℚ),.ge⟩,
  ⟨25,(5687/17088:ℚ),(21/64:ℚ),(3/76:ℚ),(941/2000:ℚ),.ge⟩,
  ⟨26,(3521/10680:ℚ),(13/40:ℚ),(61/1520:ℚ),(4737/10000:ℚ),.ge⟩,
  ⟨27,(28061/85440:ℚ),(103/320:ℚ),(79/1900:ℚ),(1219/2500:ℚ),.ge⟩,
  ⟨28,(4619/14240:ℚ),(51/160:ℚ),(159/3800:ℚ),(4857/10000:ℚ),.ge⟩,
  ⟨29,(9229/28480:ℚ),(101/320:ℚ),(83/1900:ℚ),(2513/5000:ℚ),.ge⟩,
  ⟨30,(1375/4272:ℚ),(5/16:ℚ),(17/380:ℚ),(5103/10000:ℚ),.ge⟩,
  ⟨31,(27313/85440:ℚ),(99/320:ℚ),(87/1900:ℚ),(2593/5000:ℚ),.ge⟩,
  ⟨32,(4521/14240:ℚ),(49/160:ℚ),(89/1900:ℚ),(5299/10000:ℚ),.ge⟩,
  ⟨33,(26939/85440:ℚ),(97/320:ℚ),(91/1900:ℚ),(5383/10000:ℚ),.ge⟩,
  ⟨34,(559/1780:ℚ),(3/10:ℚ),(15/304:ℚ),(2761/5000:ℚ),.ge⟩,
  ⟨35,(5329/17088:ℚ),(19/64:ℚ),(24/475:ℚ),(623/1250:ℚ),.ge⟩,
  ⟨36,(13229/42720:ℚ),(47/160:ℚ),(49/950:ℚ),(5067/10000:ℚ),.ge⟩,
  ⟨37,(8757/28480:ℚ),(93/320:ℚ),(1/19:ℚ),(519/1000:ℚ),.ge⟩,
  ⟨38,(6521/21360:ℚ),(23/80:ℚ),(51/950:ℚ),(2639/5000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) Ray.degree _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) Ray.degree _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC950_16
