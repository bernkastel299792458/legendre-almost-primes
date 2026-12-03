import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC625_36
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
  ⟨144,(4819/21360:ℚ),(17/160:ℚ),(6521/100000:ℚ),(3/100000:ℚ)⟩,
  ⟨145,(18689/85440:ℚ),(67/640:ℚ),(26191/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨146,(3017/14240:ℚ),(241/2400:ℚ),(13149/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨147,(3535/17088:ℚ),(159/1600:ℚ),(5297/80000:ℚ),(1/50000:ℚ)⟩,
  ⟨148,(1/5:ℚ),(1/10:ℚ),(831/12500:ℚ),(1/50000:ℚ)⟩,
  ⟨149,(16501/85440:ℚ),(63/640:ℚ),(26699/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨150,(2679/14240:ℚ),(77/800:ℚ),(13443/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨151,(15487/85440:ℚ),(457/4800:ℚ),(26993/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨152,(745/4272:ℚ),(19/200:ℚ),(271/4000:ℚ),(1/50000:ℚ)⟩,
  ⟨153,(14473/85440:ℚ),(19/200:ℚ),(27287/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨154,(6943/42720:ℚ),(19/200:ℚ),(13697/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨155,(4433/28480:ℚ),(19/200:ℚ),(27501/400000:ℚ),(1/50000:ℚ)⟩,
  ⟨156,(1609/10680:ℚ),(19/200:ℚ),(3461/50000:ℚ),(1/50000:ℚ)⟩,
  ⟨157,(819/5696:ℚ),(19/200:ℚ),(5559/80000:ℚ),(1/50000:ℚ)⟩,
  ⟨158,(5849/42720:ℚ),(19/200:ℚ),(13951/200000:ℚ),(1/50000:ℚ)⟩,
  ⟨159,(3031/21360:ℚ),(19/200:ℚ),(7229/100000:ℚ),(1/50000:ℚ)⟩,
  ⟨160,(1111/8544:ℚ),(19/200:ℚ),(2921/40000:ℚ),(1/50000:ℚ)⟩,
  ⟨161,(631/5340:ℚ),(19/200:ℚ),(461/6250:ℚ),(1/50000:ℚ)⟩]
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
end K1Next.Wide.OddDC625_36
