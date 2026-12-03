import WideOddDC
import OddFinal
namespace K1Next.Wide.OddDC565_36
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
  ⟨149,(3695/14952:ℚ),(13/112:ℚ),(474797/7910000:ℚ),(193/20000:ℚ)⟩,
  ⟨150,(29069/119616:ℚ),(103/896:ℚ),(3815891/63280000:ℚ),(89/20000:ℚ)⟩,
  ⟨151,(4763/19936:ℚ),(51/448:ℚ),(1916703/31640000:ℚ),(41/20000:ℚ)⟩,
  ⟨152,(27863/119616:ℚ),(101/896:ℚ),(767653/12656000:ℚ),(81/100000:ℚ)⟩,
  ⟨153,(2281/9968:ℚ),(25/224:ℚ),(192789/3164000:ℚ),(19/50000:ℚ)⟩,
  ⟨154,(26881/119616:ℚ),(99/896:ℚ),(774659/12656000:ℚ),(9/50000:ℚ)⟩,
  ⟨155,(1885/8544:ℚ),(7/64:ℚ),(55583/904000:ℚ),(9/100000:ℚ)⟩,
  ⟨156,(97/448:ℚ),(97/896:ℚ),(156333/2531200:ℚ),(1/20000:ℚ)⟩,
  ⟨157,(787/3738:ℚ),(3/28:ℚ),(122287/1977500:ℚ),(3/100000:ℚ)⟩,
  ⟨158,(8231/39872:ℚ),(95/896:ℚ),(3930699/63280000:ℚ),(1/50000:ℚ)⟩,
  ⟨159,(12101/59808:ℚ),(569/5600:ℚ),(1974107/31640000:ℚ),(1/50000:ℚ)⟩,
  ⟨160,(23711/119616:ℚ),(93/896:ℚ),(3965729/63280000:ℚ),(1/50000:ℚ)⟩,
  ⟨161,(1935/9968:ℚ),(1639/16800:ℚ),(995811/15820000:ℚ),(1/50000:ℚ)⟩,
  ⟨162,(2965/14952:ℚ),(11/112:ℚ),(104813/1582000:ℚ),(1/50000:ℚ)⟩,
  ⟨163,(769/4272:ℚ),(19/200:ℚ),(151783/2260000:ℚ),(1/50000:ℚ)⟩,
  ⟨164,(403/2492:ℚ),(19/200:ℚ),(33651/494375:ℚ),(1/50000:ℚ)⟩,
  ⟨165,(4289/29904:ℚ),(19/200:ℚ),(1091183/15820000:ℚ),(1/50000:ℚ)⟩,
  ⟨166,(633/4984:ℚ),(19/200:ℚ),(554349/7910000:ℚ),(1/50000:ℚ)⟩]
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
end K1Next.Wide.OddDC565_36
