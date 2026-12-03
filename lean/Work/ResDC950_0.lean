import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC950_0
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
  ⟨7,(123/320:ℚ),(9/40:ℚ),(159/3800:ℚ),(1059/10000:ℚ),.lcm⟩,
  ⟨8,(16367/42720:ℚ),(37/160:ℚ),(33/760:ℚ),(1067/10000:ℚ),.lcm⟩,
  ⟨9,(32627/85440:ℚ),(19/80:ℚ),(343/7600:ℚ),(951/10000:ℚ),.lcm⟩,
  ⟨10,(811/2136:ℚ),(39/160:ℚ),(89/1900:ℚ),(853/10000:ℚ),.lcm⟩,
  ⟨11,(32333/85440:ℚ),(1/4:ℚ),(23/475:ℚ),(427/5000:ℚ),.lcm⟩,
  ⟨12,(5371/14240:ℚ),(41/160:ℚ),(1/20:ℚ),(203/2500:ℚ),.lcm⟩,
  ⟨13,(10653/28480:ℚ),(21/80:ℚ),(37/760:ℚ),(5457/10000:ℚ),.lcm⟩,
  ⟨14,(8063/21360:ℚ),(43/160:ℚ),(49/950:ℚ),(1377/5000:ℚ),.lcm⟩,
  ⟨15,(6349/17088:ℚ),(11/40:ℚ),(23/475:ℚ),(7767/10000:ℚ),.lcm⟩,
  ⟨16,(5193/14240:ℚ),(9/32:ℚ),(17/380:ℚ),(7357/10000:ℚ),.lcm⟩,
  ⟨17,(10217/28480:ℚ),(23/80:ℚ),(79/1900:ℚ),(7301/10000:ℚ),.lcm⟩,
  ⟨18,(1889/5340:ℚ),(47/160:ℚ),(297/7600:ℚ),(343/500:ℚ),.lcm⟩,
  ⟨19,(29557/85440:ℚ),(3/10:ℚ),(53/1520:ℚ),(5981/10000:ℚ),.lcm⟩,
  ⟨20,(2929/8544:ℚ),(49/160:ℚ),(16/475:ℚ),(379/625:ℚ),.ge⟩,
  ⟨21,(109/320:ℚ),(5/16:ℚ),(33/950:ℚ),(5821/10000:ℚ),.ge⟩,
  ⟨22,(27/80:ℚ),(51/160:ℚ),(269/7600:ℚ),(5571/10000:ℚ),.ge⟩]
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
end K1Next.Wide.ResDC950_0
