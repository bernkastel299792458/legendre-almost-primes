import TightGram
import OddFinal
namespace K1Next.Wide.CloseFee950_12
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
  ⟨65,none,(3535/17088:ℚ),(13/64:ℚ),(-42900200000446048005068745360862803/1250000000000000000000000000000000000000:ℚ),(96888667413/100000000000:ℚ),⟨(456764061722171620594053110617/25000000000000000000000000000000:ℚ),(13433/384:ℚ),(642111779/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨66,none,(361/1780:ℚ),(1/5:ℚ),(-98177334912586555357232199008182619/5000000000000000000000000000000000000000:ℚ),(484520838677/500000000000:ℚ),⟨(174340343510630785822188502369/12500000000000000000000000000000:ℚ),(6859/200:ℚ),(638029983/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨67,none,(16981/85440:ℚ),(63/320:ℚ),(-44394880802315630211269970832050377/5000000000000000000000000000000000000000:ℚ),(484577665541/500000000000:ℚ),⟨(946696615451890293228684665259/100000000000000000000000000000000:ℚ),(322639/9600:ℚ),(2535897513/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨68,none,(8317/42720:ℚ),(31/160:ℚ),(-5648159325368161395688488178789589/2500000000000000000000000000000000000000:ℚ),(484612719887/500000000000:ℚ),⟨(241051449164586684335143741781/50000000000000000000000000000000:ℚ),(158023/4800:ℚ),(5039557397/1000000000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (TightGram.slabOK c.rad c.cut lo lo c.gain c.w ∧ TightGram.slopeRate c.rad c.cut lo c.gain c.w ≤ 0) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm Ray.degree _ _ _ _ _ _ _ fees
  obtain ⟨ok,sg⟩ := of_decide_eq_true g
  exact TightGram.ray pe r adm v.rad v.cut v.gain v.w ok sg
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=60 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.CloseFee950_12
