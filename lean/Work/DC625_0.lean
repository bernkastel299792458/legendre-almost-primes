import WideMoving
import OddFinal
namespace K1Next.Wide.DC625_0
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
  kappa : ℚ
  ratio : ℚ
  layout : SquareLayout
def rows : List Entry := [
  ⟨40,(13831/42720:ℚ),(139/5000:ℚ),(4691/10000:ℚ),.ge⟩,
  ⟨41,(1837/5696:ℚ),(73/2500:ℚ),(4853/10000:ℚ),.ge⟩,
  ⟨42,(3401/10680:ℚ),(37/1250:ℚ),(4509/10000:ℚ),.ge⟩,
  ⟨43,(27181/85440:ℚ),(157/5000:ℚ),(292/625:ℚ),.ge⟩,
  ⟨44,(4499/14240:ℚ),(81/2500:ℚ),(2421/5000:ℚ),.ge⟩,
  ⟨45,(26567/85440:ℚ),(161/5000:ℚ),(314/625:ℚ),.ge⟩,
  ⟨46,(1331/4272:ℚ),(173/5000:ℚ),(4613/10000:ℚ),.ge⟩,
  ⟨47,(99/320:ℚ),(89/2500:ℚ),(239/500:ℚ),.ge⟩,
  ⟨85,(9/40:ℚ),(107/2500:ℚ),(109/1250:ℚ),.ge⟩,
  ⟨86,(143/640:ℚ),(53/1250:ℚ),(109/1250:ℚ),.ge⟩,
  ⟨87,(18877/85440:ℚ),(209/5000:ℚ),(211/2500:ℚ),.ge⟩,
  ⟨88,(37327/170880:ℚ),(103/2500:ℚ),(401/5000:ℚ),.ge⟩,
  ⟨89,(1853/8544:ℚ),(203/5000:ℚ),(453/5000:ℚ),.ge⟩,
  ⟨90,(12211/56960:ℚ),(1/25:ℚ),(861/10000:ℚ),.ge⟩,
  ⟨91,(6061/28480:ℚ),(99/2500:ℚ),(43/500:ℚ),.ge⟩,
  ⟨92,(35939/170880:ℚ),(39/1000:ℚ),(409/5000:ℚ),.ge⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def check (v : Entry) := decide ((job v.idx).model = .square v.rad v.rad 1 ∧ v.ratio ≤ 51/100) && dcOK r (job v.idx).block v.rad v.kappa (cap v)
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ly : SquareLayout) : OnRow r fun n => squareDC ly r n (job v.idx).block v.rad (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact originalDC pe r (by decide +kernel) degree625 _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)).2 ly
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) (ac : NonzeroJob v.layout r (job v.idx).block v.rad v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨g,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  exact oscFromAC pe r (by decide +kernel) degree625 _ _ _ _ (of_decide_eq_true g).1 d v.layout ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.DC625_0
