import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee625_6
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r625
def job (j : ℕ) := plan625.jobs[j]?.getD job565_0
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
  ⟨53,none,(25391/85440:ℚ),(93/320:ℚ),(124361938643852081689/50000000000000000000000:ℚ),(122430018153/125000000000:ℚ),⟨(223019079547/10000000000000:ℚ),(25391/768:ℚ),(4382321937/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨54,none,(6301/21360:ℚ),(23/80:ℚ),(61346927109658262477/25000000000000000000000:ℚ),(489544599971/500000000000:ℚ),⟨(8037736129/312500000000:ℚ),(6301/192:ℚ),(5590497271/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨55,none,(8339/28480:ℚ),(91/320:ℚ),(241681957826348274613/100000000000000000000000:ℚ),(244674837829/250000000000:ℚ),⟨(292027078381/10000000000000:ℚ),(8339/256:ℚ),(1782939531/250000000000000000000000:ℚ),42/100⟩⟩,
  ⟨56,none,(2483/8544:ℚ),(9/32:ℚ),(237595660369749062311/100000000000000000000000:ℚ),(122283680641/125000000000:ℚ),⟨(163747748859/5000000000000:ℚ),(12415/384:ℚ),(9097933849/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨57,none,(24643/85440:ℚ),(89/320:ℚ),(46623481900471090097/20000000000000000000000:ℚ),(488899140343/500000000000:ℚ),⟨(181815676753/5000000000000:ℚ),(24643/768:ℚ),(11606170517/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨58,none,(1019/3560:ℚ),(11/40:ℚ),(228235334557489784017/100000000000000000000000:ℚ),(977284608447/1000000000000:ℚ),⟨(100113476731/2500000000000:ℚ),(1019/32:ℚ),(14805910549/1000000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo (r.tau*950) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree625 _ _ _ _ _ _ _ fees
  exact slopeFromSlab pe r adm v.rad v.cut v.gain 950 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=90 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee625_6
