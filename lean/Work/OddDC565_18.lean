import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC565_18
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  kappa : ℚ
  ratio : ℚ
def rows : List Entry := [
  ⟨131,(787/2492:ℚ),(19/200:ℚ),(17427/395500:ℚ),(18593/100000:ℚ)⟩,
  ⟨132,(1327/4272:ℚ),(19/200:ℚ),(104797/2260000:ℚ),(4623/25000:ℚ)⟩,
  ⟨133,(4595/14952:ℚ),(19/200:ℚ),(386621/7910000:ℚ),(18393/100000:ℚ)⟩,
  ⟨134,(18337/59808:ℚ),(19/200:ℚ),(1589311/31640000:ℚ),(6319/25000:ℚ)⟩,
  ⟨135,(9091/29904:ℚ),(19/200:ℚ),(162581/3164000:ℚ),(2521/10000:ℚ)⟩,
  ⟨136,(1117/3738:ℚ),(19/200:ℚ),(212351/3955000:ℚ),(4549/25000:ℚ)⟩,
  ⟨137,(849/2848:ℚ),(19/200:ℚ),(49761/904000:ℚ),(25009/100000:ℚ)⟩,
  ⟨138,(8837/29904:ℚ),(19/200:ℚ),(889067/15820000:ℚ),(779/3125:ℚ)⟩,
  ⟨139,(17519/59808:ℚ),(19/200:ℚ),(1814633/31640000:ℚ),(6203/25000:ℚ)⟩,
  ⟨140,(4369/14952:ℚ),(19/200:ℚ),(92873/1582000:ℚ),(24633/100000:ℚ)⟩,
  ⟨141,(17321/59808:ℚ),(19/200:ℚ),(1893959/31640000:ℚ),(12103/50000:ℚ)⟩,
  ⟨142,(2861/9968:ℚ),(19/200:ℚ),(965229/15820000:ℚ),(23149/100000:ℚ)⟩,
  ⟨143,(17011/59808:ℚ),(57/448:ℚ),(1966957/31640000:ℚ),(2579/12500:ℚ)⟩,
  ⟨144,(301/1068:ℚ),(23/200:ℚ),(4472/70625:ℚ),(787/5000:ℚ)⟩,
  ⟨145,(2739/9968:ℚ),(27/224:ℚ),(1035063/15820000:ℚ),(649/20000:ℚ)⟩,
  ⟨146,(10419/39872:ℚ),(107/896:ℚ),(4094487/63280000:ℚ),(67/12500:ℚ)⟩,
  ⟨147,(15271/59808:ℚ),(53/448:ℚ),(1881673/31640000:ℚ),(2201/50000:ℚ)⟩,
  ⟨148,(1431/5696:ℚ),(15/128:ℚ),(540123/9040000:ℚ),(2077/100000:ℚ)⟩]
def cap (v : Entry) := (job v.idx).block.oscillation*v.ratio
def ok (v : Entry) := decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ v.ratio≤51/100) && oddDCOK r (job v.idx).block v.lev v.kappa (cap v)
theorem checked : rows.all ok=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) : OnRow r fun n => (oddSignal r n (job v.idx).block v.lev v.cut).dc (freqOrder v.kappa n) ≤ r.unitMass n*(cap v:ℝ) := by
  exact oddDCpaid pe r (by decide +kernel) degree565 _ _ _ _ _ (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)).2
theorem osc (pe : LegendreInputs.PrimeEstimates) (v : Entry) (h : v∈rows) (ac : OddNonzero r (job v.idx).block v.lev v.cut v.kappa (cap v)) : OscillationJob r (job v.idx) := by
  obtain ⟨m,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v h)
  exact oddOsc pe r (by decide +kernel) degree565 _ _ _ _ _ (of_decide_eq_true m).1 c ac
#print axioms paid
#print axioms osc
end
end K1Next.Wide.OddDC565_18
