import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd565_0
open LegendreP2.Skeleton LegendreP2.Proofs G28 K1Tail
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option Elab.async false
abbrev r := r565
def job (j : ℕ) := plan565.jobs[j]?.getD job565_0
structure Entry where
  idx : ℕ
  lev : ℚ
  cut : ℚ
  quote : ℚ
def rows : List Entry := [
  ⟨129,(4849/14952:ℚ),(19/200:ℚ),(79296977/1000000000:ℚ)⟩,
  ⟨130,(9599/29904:ℚ),(19/200:ℚ),(85340853/1000000000:ℚ)⟩,
  ⟨131,(787/2492:ℚ),(19/200:ℚ),(95744119/1000000000:ℚ)⟩,
  ⟨132,(1327/4272:ℚ),(19/200:ℚ),(2147851/20000000:ℚ)⟩,
  ⟨133,(4595/14952:ℚ),(19/200:ℚ),(115565967/1000000000:ℚ)⟩,
  ⟨134,(18337/59808:ℚ),(19/200:ℚ),(587059/5000000:ℚ)⟩,
  ⟨135,(9091/29904:ℚ),(19/200:ℚ),(124312371/1000000000:ℚ)⟩,
  ⟨136,(1117/3738:ℚ),(19/200:ℚ),(69699163/500000000:ℚ)⟩]
def check (v : Entry) : Bool :=
  decide ((job v.idx).model=.oddTree v.lev v.cut 463181 ∧ 0<v.cut ∧ 28≤r.tau*r.lo*v.cut ∧ query (v.lev/v.cut) v.quote) &&
    (job v.idx).block.steps.all (fun s=>decide (stepOK r s v.lev v.cut v.quote))
theorem checked : rows.all check=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) (v : Entry) (hv : v∈rows) :
    ∀ s∈(job v.idx).block.steps, PrimeHeightJob r (job v.idx) s := by
  intro s hs
  obtain ⟨geo,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked v hv)
  obtain ⟨m,cpos,cut,quote⟩ := of_decide_eq_true geo
  exact paidStep pe r (by decide +kernel) degree565 (by decide +kernel) _ _ _ _ _ m cpos cut quote
    (of_decide_eq_true (List.all_eq_true.mp all s hs))
theorem count : (rows.map (fun v=>(job v.idx).block.steps.length)).sum=157 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.OddFees.ActualOdd565_0
