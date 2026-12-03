import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC950_48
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
  ⟨55,(1415/5696:ℚ),(15/64:ℚ),(103/1900:ℚ),(909/10000:ℚ),.ge⟩,
  ⟨56,(10439/42720:ℚ),(37/160:ℚ),(403/7600:ℚ),(499/5000:ℚ),.ge⟩,
  ⟨57,(20531/85440:ℚ),(73/320:ℚ),(79/1520:ℚ),(963/10000:ℚ),.ge⟩,
  ⟨58,(841/3560:ℚ),(9/40:ℚ),(387/7600:ℚ),(941/10000:ℚ),.ge⟩,
  ⟨59,(19837/85440:ℚ),(71/320:ℚ),(379/7600:ℚ),(227/2500:ℚ),.ge⟩,
  ⟨60,(1949/8544:ℚ),(7/32:ℚ),(371/7600:ℚ),(887/10000:ℚ),.ge⟩,
  ⟨61,(19063/85440:ℚ),(69/320:ℚ),(9/190:ℚ),(473/5000:ℚ),.ge⟩,
  ⟨62,(4679/21360:ℚ),(17/80:ℚ),(22/475:ℚ),(231/2500:ℚ),.ge⟩,
  ⟨63,(6123/28480:ℚ),(67/320:ℚ),(43/950:ℚ),(223/2500:ℚ),.ge⟩,
  ⟨64,(9011/42720:ℚ),(33/160:ℚ),(21/475:ℚ),(43/500:ℚ),.ge⟩,
  ⟨65,(3535/17088:ℚ),(13/64:ℚ),(41/950:ℚ),(841/10000:ℚ),.ge⟩,
  ⟨66,(361/1780:ℚ),(1/5:ℚ),(319/7600:ℚ),(917/10000:ℚ),.ge⟩,
  ⟨67,(16981/85440:ℚ),(63/320:ℚ),(311/7600:ℚ),(449/5000:ℚ),.ge⟩,
  ⟨68,(8317/42720:ℚ),(31/160:ℚ),(303/7600:ℚ),(54/625:ℚ),.ge⟩]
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
end K1Next.Wide.ResDC950_48
