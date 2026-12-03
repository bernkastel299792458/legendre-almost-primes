import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC625_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r625
def job (j : ℕ) := plan625.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
def rows : List Entry := [
  ⟨0,(3391/4272:ℚ),(93/500:ℚ),(1263/20000:ℚ),(1/50000:ℚ)⟩,
  ⟨1,(67553/85440:ℚ),(3/16:ℚ),(24993/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨2,(11241/14240:ℚ),(61/320:ℚ),(12483/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨3,(67339/85440:ℚ),(31/160:ℚ),(24939/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨4,(2131/2670:ℚ),(63/320:ℚ),(1647/25000:ℚ),(1/50000:ℚ)⟩,
  ⟨5,(51/64:ℚ),(1/5:ℚ),(1053/16000:ℚ),(1/50000:ℚ)⟩,
  ⟨6,(33989/42720:ℚ),(13/64:ℚ),(13149/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨7,(67711/85440:ℚ),(33/160:ℚ),(26031/400000:ℚ),(3/100000:ℚ)⟩,
  ⟨8,(16901/21360:ℚ),(67/320:ℚ),(6501/100000:ℚ),(3/100000:ℚ)⟩,
  ⟨9,(22499/28480:ℚ),(17/80:ℚ),(25977/400000:ℚ),(1/20000:ℚ)⟩,
  ⟨10,(6739/8544:ℚ),(69/320:ℚ),(519/8000:ℚ),(7/100000:ℚ)⟩,
  ⟨119,(7129/21360:ℚ),(19/200:ℚ),(4151/100000:ℚ),(20259/100000:ℚ)⟩,
  ⟨120,(14071/42720:ℚ),(19/200:ℚ),(8609/200000:ℚ),(1009/5000:ℚ)⟩,
  ⟨121,(3491/10680:ℚ),(19/200:ℚ),(2239/50000:ℚ),(10051/50000:ℚ)⟩,
  ⟨122,(4619/14240:ℚ),(19/200:ℚ),(9303/200000:ℚ),(801/4000:ℚ)⟩,
  ⟨123,(1367/4272:ℚ),(19/200:ℚ),(961/20000:ℚ),(19949/100000:ℚ)⟩,
  ⟨124,(4521/14240:ℚ),(19/200:ℚ),(9957/200000:ℚ),(9937/50000:ℚ)⟩,
  ⟨125,(841/2670:ℚ),(19/200:ℚ),(161/3125:ℚ),(99/500:ℚ)⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def ok (v : Entry) := decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ v.ratio≤51/100) && oddDCOK r (job v.idx).block v.lev v.kappa (cap v)
theorem checked : rows.all ok=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) : OnRow r fun n => (oddSignal r n (job v.idx).block v.lev v.cut).dc (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact oddDCpaid pe r (by decide +kernel) degree625 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)).2
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) (ac : OddNonzero r (job v.idx).block v.lev v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨m,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)
  exact oddOsc pe r (by decide +kernel) degree625 _ _ _ _ _ (of_decide_eq_true m).1 c ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.OddDC625_0
