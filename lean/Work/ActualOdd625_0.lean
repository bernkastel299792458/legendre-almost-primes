import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd625_0
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r625
def job (j : ℕ) := plan625.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  quote : ℚ
def rows : List Entry := [
  ⟨119,(7129/21360:ℚ),(19/200:ℚ),(32092667/500000000:ℚ)⟩,
  ⟨120,(14071/42720:ℚ),(19/200:ℚ),(70808573/1000000000:ℚ)⟩,
  ⟨121,(3491/10680:ℚ),(19/200:ℚ),(9358963/125000000:ℚ)⟩,
  ⟨122,(4619/14240:ℚ),(19/200:ℚ),(79180497/1000000000:ℚ)⟩,
  ⟨123,(1367/4272:ℚ),(19/200:ℚ),(21822377/250000000:ℚ)⟩,
  ⟨124,(4521/14240:ℚ),(19/200:ℚ),(92265059/1000000000:ℚ)⟩,
  ⟨125,(841/2670:ℚ),(19/200:ℚ),(97518501/1000000000:ℚ)⟩,
  ⟨126,(4423/14240:ℚ),(19/200:ℚ),(26863391/250000000:ℚ)⟩]
def check (v : Entry) : Bool :=
  decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ 0<v.cut ∧ 28≤r.tau*r.lo*v.cut ∧ query (v.lev/v.cut) v.quote) &&
    (job v.idx).block.steps.all (fun s=>decide (stepOK r s v.lev v.cut v.quote))
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) :
    ∀ s∈(job v.idx).block.steps, PrimeHeightJob r (job v.idx) s := by
  intro s hs
  obtain ⟨geo,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  obtain ⟨m,cpos,cut,quote⟩ := of_decide_eq_true geo
  exact paidStep pe r (by decide +kernel) degree625 (by decide +kernel) _ _ _ _ _ m cpos cut quote
    (of_decide_eq_true (List.all_eq_true.mp all s hs))
theorem count : (rows.map (fun v=>(job v.idx).block.steps.length)).sum=120 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.OddFees.ActualOdd625_0
