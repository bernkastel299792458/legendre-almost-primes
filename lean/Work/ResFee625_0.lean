import RestrictedPlan
import OddFinal
namespace K1Next.Wide.ResFee625_0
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
  ⟨39,some [0,1,2,3,4,5],(9283/28480:ℚ),(13/40:ℚ),(13078924371215929829/5000000000000000000000:ℚ),(980790233793/1000000000000:ℚ),⟨(14563902633/5000000000000:ℚ),(9283/256:ℚ),(178541047/1000000000000000000000000:ℚ),42/100⟩⟩,
  ⟨48,none,(13123/42720:ℚ),(49/160:ℚ),(261532778226345563669/100000000000000000000000:ℚ),(196157479443/200000000000:ℚ),⟨(1907961491/625000000000:ℚ),(13123/384:ℚ),(359875753/250000000000000000000000:ℚ),42/100⟩⟩,
  ⟨49,none,(26059/85440:ℚ),(97/320:ℚ),(130096144204977786001/50000000000000000000000:ℚ),(98064652341/100000000000:ℚ),⟨(61588400537/10000000000000:ℚ),(26059/768:ℚ),(918181841/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨50,none,(811/2670:ℚ),(3/10:ℚ),(16038647525467111871/6250000000000000000000:ℚ),(15316725817/15625000000:ℚ),⟨(15508883809/1250000000000:ℚ),(811/24:ℚ),(1055445573/500000000000000000000000:ℚ),42/100⟩⟩,
  ⟨51,none,(5153/17088:ℚ),(19/64:ℚ),(254329249119514857497/100000000000000000000000:ℚ),(980029723591/1000000000000:ℚ),⟨(156467107617/10000000000000:ℚ),(25765/768:ℚ),(673212211/250000000000000000000000:ℚ),42/100⟩⟩,
  ⟨52,none,(4263/14240:ℚ),(47/160:ℚ),(251701009262473822633/100000000000000000000000:ℚ),(19595065943/20000000000:ℚ),⟨(11840278327/625000000000:ℚ),(4263/128:ℚ),(107351507/31250000000000000000000:ℚ),42/100⟩⟩]
abbrev lo := r.tau*r.lo
def test (c : Entry) := decide (restrictedSlabOK c.rad c.cut lo (r.tau*950) c.gain c.w) && restrictedJobCheck r (job c.idx) c.pick c.rad c.cut c.gain c.alpha
theorem checked : entries.all test=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈entries) : ∀s∈partSteps (job v.idx) v.pick, PrimeHeightJob r (job v.idx) s := by
  obtain ⟨g,fees⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  apply restrictedJobFees r adm degree625 _ _ _ _ _ _ _ fees
  exact slopeFromSlab pe r adm v.rad v.cut v.gain 950 v.w (by decide +kernel) (of_decide_eq_true g)
theorem priceCount : (entries.map (fun v=>(partSteps (job v.idx) v.pick).length)).sum=81 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.ResFee625_0
