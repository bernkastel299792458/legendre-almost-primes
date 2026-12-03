import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC565_0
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
  ⟨0,(93647/119616:ℚ),(37/200:ℚ),(3685263/63280000:ℚ),(1/50000:ℚ)⟩,
  ⟨1,(1133/1424:ℚ),(83/448:ℚ),(141387/2260000:ℚ),(1/50000:ℚ)⟩,
  ⟨2,(93337/119616:ℚ),(3/16:ℚ),(3662889/63280000:ℚ),(7/100000:ℚ)⟩,
  ⟨3,(47431/59808:ℚ),(85/448:ℚ),(1968231/31640000:ℚ),(1/50000:ℚ)⟩,
  ⟨4,(94819/119616:ℚ),(43/224:ℚ),(3944259/63280000:ℚ),(1/50000:ℚ)⟩,
  ⟨5,(3949/4984:ℚ),(87/448:ℚ),(494007/7910000:ℚ),(3/100000:ℚ)⟩,
  ⟨6,(31503/39872:ℚ),(11/56:ℚ),(784377/12656000:ℚ),(3/100000:ℚ)⟩,
  ⟨7,(47233/59808:ℚ),(89/448:ℚ),(1964841/31640000:ℚ),(1/25000:ℚ)⟩,
  ⟨8,(13457/17088:ℚ),(45/224:ℚ),(557073/9040000:ℚ),(3/50000:ℚ)⟩,
  ⟨9,(23539/29904:ℚ),(13/64:ℚ),(976827/15820000:ℚ),(7/100000:ℚ)⟩,
  ⟨10,(31371/39872:ℚ),(23/112:ℚ),(783021/12656000:ℚ),(9/100000:ℚ)⟩,
  ⟨11,(15641/19936:ℚ),(93/448:ℚ),(1942467/31640000:ℚ),(1/6250:ℚ)⟩,
  ⟨12,(93803/119616:ℚ),(47/224:ℚ),(3892731/63280000:ℚ),(1/5000:ℚ)⟩,
  ⟨13,(2923/3738:ℚ),(95/448:ℚ),(24141/395500:ℚ),(7/20000:ℚ)⟩,
  ⟨14,(93493/119616:ℚ),(3/14:ℚ),(3870357/63280000:ℚ),(9/20000:ℚ)⟩,
  ⟨15,(25/32:ℚ),(97/448:ℚ),(277011/4520000:ℚ),(29/50000:ℚ)⟩,
  ⟨129,(4849/14952:ℚ),(19/200:ℚ),(310459/7910000:ℚ),(18801/100000:ℚ)⟩,
  ⟨130,(9599/29904:ℚ),(19/200:ℚ),(660581/15820000:ℚ),(2337/12500:ℚ)⟩]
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
end K1Next.Wide.OddDC565_0
