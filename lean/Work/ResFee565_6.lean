import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee565_6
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
  ⟨59,none,(16567/59808:ℚ),(61/224:ℚ),(387540278358931204383/100000000000000000000000:ℚ),(989094164241/1000000000000:ℚ),⟨(170455213651/10000000000000:ℚ),(1872071/67200:ℚ),(796778713879/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨60,none,(4103/14952:ℚ),(15/56:ℚ),(380425639231832969487/100000000000000000000000:ℚ),(494172763831/500000000000:ℚ),⟨(241748329399/10000000000000:ℚ),(463639/16800:ℚ),(20680554583/20000000000000000000000:ℚ),42/100⟩⟩,
  ⟨61,none,(5419/19936:ℚ),(59/224:ℚ),(92948912024425883297/25000000000000000000000:ℚ),(197487476069/200000000000:ℚ),⟨(78731904821/2500000000000:ℚ),(612347/22400:ℚ),(134192006651/100000000000000000000000:ℚ),42/100⟩⟩,
  ⟨62,none,(8023/29904:ℚ),(29/112:ℚ),(73323623810624818887/20000000000000000000000:ℚ),(246723187163/250000000000:ℚ),⟨(355232073671/10000000000000:ℚ),(906599/33600:ℚ),(191345024071/100000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo (r.tau*625) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree565 _ _ _ _ _ _ _ fees
  exact slopeFromSlab pe r adm v.rad v.cut v.gain 625 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=90 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee565_6
