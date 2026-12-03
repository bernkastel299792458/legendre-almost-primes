import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC625_18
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
  ⟨126,(4423/14240:ℚ),(19/200:ℚ),(10611/200000:ℚ),(9863/50000:ℚ)⟩,
  ⟨127,(6581/21360:ℚ),(19/200:ℚ),(5479/100000:ℚ),(9827/50000:ℚ)⟩,
  ⟨128,(2611/8544:ℚ),(19/200:ℚ),(2261/40000:ℚ),(19581/100000:ℚ)⟩,
  ⟨129,(3217/10680:ℚ),(19/200:ℚ),(2903/50000:ℚ),(1219/6250:ℚ)⟩,
  ⟨130,(12761/42720:ℚ),(19/200:ℚ),(11959/200000:ℚ),(19409/100000:ℚ)⟩,
  ⟨131,(2109/7120:ℚ),(19/200:ℚ),(6153/100000:ℚ),(19223/100000:ℚ)⟩,
  ⟨132,(12467/42720:ℚ),(19/200:ℚ),(12613/200000:ℚ),(18509/100000:ℚ)⟩,
  ⟨133,(103/356:ℚ),(19/200:ℚ),(81/1250:ℚ),(2007/12500:ℚ)⟩,
  ⟨134,(12253/42720:ℚ),(19/200:ℚ),(13307/200000:ℚ),(1253/12500:ℚ)⟩,
  ⟨135,(7813/28480:ℚ),(77/640:ℚ),(26481/400000:ℚ),(537/20000:ℚ)⟩,
  ⟨136,(5833/21360:ℚ),(133/1200:ℚ),(6707/100000:ℚ),(1337/100000:ℚ)⟩,
  ⟨137,(1527/5696:ℚ),(15/128:ℚ),(5019/80000:ℚ),(283/3125:ℚ)⟩,
  ⟨138,(11239/42720:ℚ),(87/800:ℚ),(12641/200000:ℚ),(77/2500:ℚ)⟩,
  ⟨139,(7297/28480:ℚ),(73/640:ℚ),(25389/400000:ℚ),(841/100000:ℚ)⟩,
  ⟨140,(2663/10680:ℚ),(9/80:ℚ),(3187/50000:ℚ),(227/100000:ℚ)⟩,
  ⟨141,(6959/28480:ℚ),(71/640:ℚ),(25683/400000:ℚ),(37/50000:ℚ)⟩,
  ⟨142,(2029/8544:ℚ),(251/2400:ℚ),(2579/40000:ℚ),(21/100000:ℚ)⟩,
  ⟨143,(19703/85440:ℚ),(497/4800:ℚ),(25897/400000:ℚ),(7/100000:ℚ)⟩]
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
end K1Next.Wide.OddDC625_18
