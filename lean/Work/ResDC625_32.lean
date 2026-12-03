import RestrictedMoving
import OddFinal
namespace K1Next.Wide.ResDC625_32
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r625
def job (j : ℕ) := plan625.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  rad : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨51,(5153/17088:ℚ),(19/64:ℚ),(201/5000:ℚ),(2553/5000:ℚ),.ge⟩,
  ⟨52,(4263/14240:ℚ),(47/160:ℚ),(207/5000:ℚ),(473/1000:ℚ),.ge⟩,
  ⟨53,(25391/85440:ℚ),(93/320:ℚ),(53/1250:ℚ),(4937/10000:ℚ),.ge⟩,
  ⟨54,(6301/21360:ℚ),(23/80:ℚ),(217/5000:ℚ),(322/625:ℚ),.ge⟩,
  ⟨55,(8339/28480:ℚ),(91/320:ℚ),(223/5000:ℚ),(4773/10000:ℚ),.ge⟩,
  ⟨56,(2483/8544:ℚ),(9/32:ℚ),(57/1250:ℚ),(1257/2500:ℚ),.ge⟩,
  ⟨57,(24643/85440:ℚ),(89/320:ℚ),(233/5000:ℚ),(5263/10000:ℚ),.ge⟩,
  ⟨58,(1019/3560:ℚ),(11/40:ℚ),(239/5000:ℚ),(4867/10000:ℚ),.ge⟩,
  ⟨59,(24349/85440:ℚ),(87/320:ℚ),(123/2500:ℚ),(2537/5000:ℚ),.ge⟩,
  ⟨60,(4027/14240:ℚ),(43/160:ℚ),(251/5000:ℚ),(5189/10000:ℚ),.ge⟩,
  ⟨61,(4795/17088:ℚ),(17/64:ℚ),(32/625:ℚ),(1023/2000:ℚ),.ge⟩,
  ⟨62,(5947/21360:ℚ),(21/80:ℚ),(131/2500:ℚ),(2047/5000:ℚ),.ge⟩,
  ⟨63,(7867/28480:ℚ),(83/320:ℚ),(267/5000:ℚ),(781/2500:ℚ),.ge⟩,
  ⟨64,(9067/34176:ℚ),(33/128:ℚ),(1/20:ℚ),(3223/10000:ℚ),.ge⟩,
  ⟨65,(3769/14240:ℚ),(41/160:ℚ),(127/2500:ℚ),(613/2500:ℚ),.ge⟩,
  ⟨66,(45121/170880:ℚ),(163/640:ℚ),(257/5000:ℚ),(983/5000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.cut 1 ∧ v.ratio < 1) && restrictedOK r (job v.idx).block v.rad v.cut v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => restrictedDC ly r n (job v.idx).block v.rad v.cut (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact restrictedPayment pe r (by decide +kernel) degree625 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : RestrictedNonzero v.layout r (job v.idx).block v.rad v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact restrictedOscFromAC pe r (by decide +kernel) degree625 _ _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.ResDC625_32
