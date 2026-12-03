import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd565_24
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
  ⟨153,(2281/9968:ℚ),(25/224:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨154,(26881/119616:ℚ),(99/896:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨155,(1885/8544:ℚ),(7/64:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨156,(97/448:ℚ),(97/896:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨157,(787/3738:ℚ),(3/28:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨158,(8231/39872:ℚ),(95/896:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨159,(12101/59808:ℚ),(569/5600:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨160,(23711/119616:ℚ),(93/896:ℚ),(189227283/1000000000:ℚ)⟩]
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
theorem count : (rows.map (fun v=>(job v.idx).block.steps.length)).sum=50 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.OddFees.ActualOdd565_24
