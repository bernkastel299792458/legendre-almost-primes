import TightGram
import OddFinal
namespace K1Next.Wide.CloseFee565_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
theorem adm : r.Admissible := by decide +kernel
structure Entry where
  idx : ℕ
  pick : Option (List ℕ)
  rad : ℚ
  cut : ℚ
  gain : ℚ
  alpha : ℚ
  w : GramWitness
def entries : List Entry := [
  ⟨68,none,(30283/119616:ℚ),(113/448:ℚ),(39728393578561898242670019703039634467/10000000000000000000000000000000000000000:ℚ),(990122321297/1000000000000:ℚ),⟨(185265041419387989064503360993/50000000000000000000000000000000:ℚ),(3421979/134400:ℚ),(8757126641963/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨69,none,(60299/239232:ℚ),(225/896:ℚ),(39727586934082426746529425062090826541/10000000000000000000000000000000000000000:ℚ),(495060794839/500000000000:ℚ),⟨(372173822516824931848888457221/100000000000000000000000000000000:ℚ),(6813787/268800:ℚ),(9797342209603/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨70,none,(67/267:ℚ),(1/4:ℚ),(19863386547101210601737044826409938553/5000000000000000000000000000000000000000:ℚ),(495060425243/500000000000:ℚ),⟨(93458052765178719786886542193/25000000000000000000000000000000:ℚ),(7571/300:ℚ),(685069988541/62500000000000000000000:ℚ),42/100⟩⟩,
  ⟨71,none,(59765/239232:ℚ),(223/896:ℚ),(198629759810909015056645825508733383/50000000000000000000000000000000000000:ℚ),(495060051809/500000000000:ℚ),⟨(375505445171304494950528813969/100000000000000000000000000000000:ℚ),(1350689/53760:ℚ),(153289209799/12500000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (TightGram.slabOK c.rad c.cut lo (r.tau*625) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree565 _ _ _ _ _ _ _ fees
  exact TightGram.bounded pe r adm v.rad v.cut v.gain 625 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=25 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.CloseFee565_0
