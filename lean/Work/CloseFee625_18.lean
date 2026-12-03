import TightGram
import OddFinal
namespace K1Next.Wide.CloseFee625_18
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
  ⟨82,none,(39569/170880:ℚ),(147/640:ℚ),(25943581329998905935317788177762732119/10000000000000000000000000000000000000000:ℚ),(490287312357/500000000000:ℚ),⟨(812001721069268149785448355059/100000000000000000000000000000000:ℚ),(39569/1536:ℚ),(6487994101997/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨83,none,(19571/85440:ℚ),(73/320:ℚ),(26117928158206654968201847401320262633/10000000000000000000000000000000000000000:ℚ),(490379205363/500000000000:ℚ),⟨(409605815632847900291285024829/100000000000000000000000000000000:ℚ),(19571/768:ℚ),(2141815509417/250000000000000000000000:ℚ),42/100⟩⟩,
  ⟨84,none,(7775/34176:ℚ),(29/128:ℚ),(26116972803557225823274602695548750429/10000000000000000000000000000000000000000:ℚ),(980757569563/1000000000000:ℚ),⟨(412424866071132650118142193079/100000000000000000000000000000000:ℚ),(38875/1536:ℚ),(10193765667529/1000000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (TightGram.slabOK c.rad c.cut lo (r.tau*950) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree625 _ _ _ _ _ _ _ fees
  exact TightGram.bounded pe r adm v.rad v.cut v.gain 950 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=24 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.CloseFee625_18
