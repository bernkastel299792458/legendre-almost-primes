import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC950_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
def rows : List Entry := [
  ⟨0,(3455/4272:ℚ),(93/500:ℚ),(27277/380000:ℚ),(1/50000:ℚ)⟩,
  ⟨1,(34363/42720:ℚ),(3/16:ℚ),(269977/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨2,(2161/2670:ℚ),(31/160:ℚ),(34823/475000:ℚ),(1/50000:ℚ)⟩,
  ⟨3,(11463/14240:ℚ),(1/5:ℚ),(275791/3800000:ℚ),(1/50000:ℚ)⟩,
  ⟨4,(17141/21360:ℚ),(33/160:ℚ),(137639/1900000:ℚ),(1/50000:ℚ)⟩,
  ⟨5,(6835/8544:ℚ),(17/80:ℚ),(54953/760000:ℚ),(1/50000:ℚ)⟩,
  ⟨6,(8497/10680:ℚ),(7/32:ℚ),(67993/950000:ℚ),(1/50000:ℚ)⟩,
  ⟨78,(3611/10680:ℚ),(19/200:ℚ),(45761/950000:ℚ),(6931/50000:ℚ)⟩,
  ⟨79,(4779/14240:ℚ),(19/200:ℚ),(189637/3800000:ℚ),(6903/50000:ℚ)⟩,
  ⟨80,(1423/4272:ℚ),(19/200:ℚ),(19623/380000:ℚ),(13751/100000:ℚ)⟩,
  ⟨81,(4681/14240:ℚ),(19/200:ℚ),(202063/3800000:ℚ),(428/3125:ℚ)⟩,
  ⟨82,(871/2670:ℚ),(19/200:ℚ),(13041/237500:ℚ),(6821/50000:ℚ)⟩,
  ⟨83,(13829/42720:ℚ),(19/200:ℚ),(215249/3800000:ℚ),(13589/100000:ℚ)⟩,
  ⟨84,(6821/21360:ℚ),(19/200:ℚ),(110541/1900000:ℚ),(423/3125:ℚ)⟩,
  ⟨85,(2707/8544:ℚ),(19/200:ℚ),(9107/152000:ℚ),(3371/25000:ℚ)⟩,
  ⟨86,(1119/3560:ℚ),(19/200:ℚ),(58567/950000:ℚ),(13433/100000:ℚ)⟩,
  ⟨87,(13241/42720:ℚ),(19/200:ℚ),(240101/3800000:ℚ),(6691/50000:ℚ)⟩,
  ⟨88,(2189/7120:ℚ),(19/200:ℚ),(123347/1900000:ℚ),(3333/25000:ℚ)⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def ok (v : Entry) := decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ v.ratio≤51/100) && oddDCOK r (job v.idx).block v.lev v.kappa (cap v)
theorem checked : rows.all ok=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) : OnRow r fun n => (oddSignal r n (job v.idx).block v.lev v.cut).dc (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact oddDCpaid pe r (by decide +kernel) Ray.degree _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)).2
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) (ac : OddNonzero r (job v.idx).block v.lev v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨m,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)
  exact oddOsc pe r (by decide +kernel) Ray.degree _ _ _ _ _ (of_decide_eq_true m).1 c ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.OddDC950_0
