import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC565_16
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨32,(28069/79744:ℚ),(57/224:ℚ),(49/2260:ℚ),(7877/10000:ℚ),.lcm⟩,
  ⟨33,(20929/59808:ℚ),(115/448:ℚ),(93/4520:ℚ),(7913/10000:ℚ),.lcm⟩,
  ⟨34,(83225/239232:ℚ),(29/112:ℚ),(11/565:ℚ),(7943/10000:ℚ),.lcm⟩,
  ⟨35,(13789/39872:ℚ),(117/448:ℚ),(83/4520:ℚ),(7971/10000:ℚ),.lcm⟩,
  ⟨36,(11749/34176:ℚ),(59/224:ℚ),(39/2260:ℚ),(7997/10000:ℚ),.lcm⟩,
  ⟨37,(3397/9968:ℚ),(17/64:ℚ),(71/4520:ℚ),(7387/10000:ℚ),.lcm⟩,
  ⟨38,(40609/119616:ℚ),(15/56:ℚ),(73/4520:ℚ),(1887/2500:ℚ),.lcm⟩,
  ⟨39,(20171/59808:ℚ),(61/224:ℚ),(69/4520:ℚ),(7099/10000:ℚ),.lcm⟩,
  ⟨40,(2495/7476:ℚ),(31/112:ℚ),(63/4520:ℚ),(6923/10000:ℚ),.lcm⟩,
  ⟨41,(19805/59808:ℚ),(2/7:ℚ),(69/4520:ℚ),(6289/10000:ℚ),.ge⟩,
  ⟨42,(9797/29904:ℚ),(33/112:ℚ),(15/904:ℚ),(47/80:ℚ),.ge⟩,
  ⟨43,(2777/8544:ℚ),(17/56:ℚ),(83/4520:ℚ),(673/1250:ℚ),.ge⟩,
  ⟨44,(1607/4984:ℚ),(5/16:ℚ),(91/4520:ℚ),(1239/2500:ℚ),.ge⟩,
  ⟨56,(2143/7476:ℚ),(2/7:ℚ),(22/565:ℚ),(1267/2500:ℚ),.ge⟩,
  ⟨57,(2419/8544:ℚ),(9/32:ℚ),(183/4520:ℚ),(4567/10000:ℚ),.ge⟩,
  ⟨58,(8389/29904:ℚ),(31/112:ℚ),(19/452:ℚ),(5129/10000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) degree565 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) degree565 _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC565_16
