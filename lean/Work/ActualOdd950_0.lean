import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd950_0
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := Ray.r
def job (j : ℕ) := Ray.terminalPlan.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  quote : ℚ
def rows : List Entry := [
  ⟨78,(3611/10680:ℚ),(19/200:ℚ),(29107343/500000000:ℚ)⟩,
  ⟨79,(4779/14240:ℚ),(19/200:ℚ),(30790261/500000000:ℚ)⟩,
  ⟨80,(1423/4272:ℚ),(19/200:ℚ),(16283377/250000000:ℚ)⟩,
  ⟨81,(4681/14240:ℚ),(19/200:ℚ),(17962539/250000000:ℚ)⟩,
  ⟨82,(871/2670:ℚ),(19/200:ℚ),(19000051/250000000:ℚ)⟩,
  ⟨83,(13829/42720:ℚ),(19/200:ℚ),(156929/1953125:ℚ)⟩,
  ⟨84,(6821/21360:ℚ),(19/200:ℚ),(8856661/100000000:ℚ)⟩,
  ⟨85,(2707/8544:ℚ),(19/200:ℚ),(234029/2500000:ℚ)⟩]
def check (v : Entry) : Bool :=
  decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ 0<v.cut ∧ 28≤r.tau*r.lo*v.cut ∧ query (v.lev/v.cut) v.quote) &&
    (job v.idx).block.steps.all (fun s=>decide (stepOK r s v.lev v.cut v.quote))
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) :
    ∀ s∈(job v.idx).block.steps, PrimeHeightJob r (job v.idx) s := by
  intro s hs
  obtain ⟨geo,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  obtain ⟨m,cpos,cut,quote⟩ := of_decide_eq_true geo
  exact paidStep pe r (by decide +kernel) Ray.degree (by decide +kernel) _ _ _ _ _ m cpos cut quote
    (of_decide_eq_true (List.all_eq_true.mp all s hs))
theorem count : (rows.map (fun v=>(job v.idx).block.steps.length)).sum=120 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.OddFees.ActualOdd950_0
