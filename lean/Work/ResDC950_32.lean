import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC950_32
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
  ⟨39,(25897/85440:ℚ),(91/320:ℚ),(26/475:ℚ),(671/1250:ℚ),.ge⟩,
  ⟨40,(857/2848:ℚ),(9/32:ℚ),(53/950:ℚ),(5461/10000:ℚ),.ge⟩,
  ⟨41,(25523/85440:ℚ),(89/320:ℚ),(27/475:ℚ),(5573/10000:ℚ),.ge⟩,
  ⟨42,(3167/10680:ℚ),(11/40:ℚ),(11/190:ℚ),(1423/2500:ℚ),.ge⟩,
  ⟨43,(25229/85440:ℚ),(87/320:ℚ),(451/7600:ℚ),(5829/10000:ℚ),.ge⟩,
  ⟨44,(12521/42720:ℚ),(43/160:ℚ),(459/7600:ℚ),(5837/10000:ℚ),.ge⟩,
  ⟨45,(1657/5696:ℚ),(17/64:ℚ),(117/1900:ℚ),(4887/10000:ℚ),.ge⟩,
  ⟨46,(6167/21360:ℚ),(21/80:ℚ),(119/1900:ℚ),(921/2500:ℚ),.ge⟩,
  ⟨47,(23921/85440:ℚ),(83/320:ℚ),(463/7600:ℚ),(511/2000:ℚ),.ge⟩,
  ⟨48,(11867/42720:ℚ),(41/160:ℚ),(471/7600:ℚ),(111/1250:ℚ),.ge⟩,
  ⟨49,(23387/85440:ℚ),(81/320:ℚ),(463/7600:ℚ),(191/2000:ℚ),.ge⟩,
  ⟨50,(24/89:ℚ),(1/4:ℚ),(91/1520:ℚ),(943/10000:ℚ),.ge⟩,
  ⟨51,(22693/85440:ℚ),(79/320:ℚ),(447/7600:ℚ),(37/400:ℚ),.ge⟩,
  ⟨52,(3711/14240:ℚ),(39/160:ℚ),(109/1900:ℚ),(991/10000:ℚ),.ge⟩,
  ⟨53,(21919/85440:ℚ),(77/320:ℚ),(107/1900:ℚ),(121/1250:ℚ),.ge⟩,
  ⟨54,(5393/21360:ℚ),(19/80:ℚ),(21/380:ℚ),(467/5000:ℚ),.ge⟩]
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
end K1Next.Wide.ResDC950_32
