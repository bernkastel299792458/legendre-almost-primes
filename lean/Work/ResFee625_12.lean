import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee625_12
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
  ⟨59,none,(24349/85440:ℚ),(87/320:ℚ),(217721794016361957887/100000000000000000000000:ℚ),(488089025897/500000000000:ℚ),⟨(470892828509/10000000000000:ℚ),(24349/768:ℚ),(17019323421/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨60,none,(4027/14240:ℚ),(43/160:ℚ),(52906907639127706307/25000000000000000000000:ℚ),(97553679129/100000000000:ℚ),⟨(509404754259/10000000000000:ℚ),(4027/128:ℚ),(2713928997/125000000000000000000000:ℚ),42/100⟩⟩,
  ⟨61,none,(4795/17088:ℚ),(17/64:ℚ),(205083848603586310617/100000000000000000000000:ℚ),(243712050631/250000000000:ℚ),⟨(137167462153/2500000000000:ℚ),(23975/768:ℚ),(3462140269/125000000000000000000000:ℚ),42/100⟩⟩,
  ⟨62,none,(5947/21360:ℚ),(21/80:ℚ),(99038125473917083687/50000000000000000000000:ℚ),(974110791051/1000000000000:ℚ),⟨(588710735831/10000000000000:ℚ),(5947/192:ℚ),(7066605077/200000000000000000000000:ℚ),42/100⟩⟩,
  ⟨63,none,(7867/28480:ℚ),(83/320:ℚ),(190590031034270549341/100000000000000000000000:ℚ),(973322998289/1000000000000:ℚ),⟨(629550968007/10000000000000:ℚ),(7867/256:ℚ),(5634261739/125000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo (r.tau*950) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree625 _ _ _ _ _ _ _ fees
  exact slopeFromSlab pe r adm v.rad v.cut v.gain 950 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=75 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee625_12
