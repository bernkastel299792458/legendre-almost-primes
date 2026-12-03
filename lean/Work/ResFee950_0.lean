import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee950_0
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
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
  ⟨49,some [0,1,2,3,4,5,6,7,8,9,10,11],(23387/85440:ℚ),(81/320:ℚ),(-81633042141388172281/100000000000000000000000:ℚ),(120080993739/125000000000:ℚ),⟨(156475556679/2000000000000:ℚ),(444353/9600:ℚ),(4453/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨50,none,(24/89:ℚ),(1/4:ℚ),(-75375373071130404989/100000000000000000000000:ℚ),(961307079427/1000000000000:ℚ),⟨(378559108679/5000000000000:ℚ),(228/5:ℚ),(1671/100000000000000000000000:ℚ),42/100⟩⟩,
  ⟨51,none,(22693/85440:ℚ),(79/320:ℚ),(-8661820836738613331/12500000000000000000000:ℚ),(480973795909/500000000000:ℚ),⟨(29246110001/400000000000:ℚ),(431167/9600:ℚ),(1611/50000000000000000000000:ℚ),42/100⟩⟩,
  ⟨52,none,(3711/14240:ℚ),(39/160:ℚ),(-56969702629723634771/100000000000000000000000:ℚ),(963245471999/1000000000000:ℚ),⟨(66858645199/1000000000000:ℚ),(70509/1600:ℚ),(73687/1000000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo lo c.gain c.w ∧ K1Next.raySlope c.rad c.cut lo c.gain c.w ≤ 0) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm Ray.degree _ _ _ _ _ _ _ fees
  obtain ⟨ok,sg⟩ := of_decide_eq_true g
  exact slopeFromRay pe r adm v.rad v.cut v.gain v.w ok sg
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=57 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee950_0
