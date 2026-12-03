import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd625_8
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
  ⟨127,(6581/21360:ℚ),(19/200:ℚ),(113591477/1000000000:ℚ)⟩,
  ⟨128,(2611/8544:ℚ),(19/200:ℚ),(60019353/500000000:ℚ)⟩,
  ⟨129,(3217/10680:ℚ),(19/200:ℚ),(132239173/1000000000:ℚ)⟩,
  ⟨130,(12761/42720:ℚ),(19/200:ℚ),(27948557/200000000:ℚ)⟩,
  ⟨131,(2109/7120:ℚ),(19/200:ℚ),(147716079/1000000000:ℚ)⟩,
  ⟨132,(12467/42720:ℚ),(19/200:ℚ),(81336933/500000000:ℚ)⟩,
  ⟨133,(103/356:ℚ),(19/200:ℚ),(171983097/1000000000:ℚ)⟩,
  ⟨134,(12253/42720:ℚ),(19/200:ℚ),(181773161/1000000000:ℚ)⟩]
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
end K1Next.Wide.OddFees.ActualOdd625_8
