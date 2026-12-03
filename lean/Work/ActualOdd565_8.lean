import OddPricing
import OddFinal
namespace K1Next.Wide.OddFees.ActualOdd565_8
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
  ⟨137,(849/2848:ℚ),(19/200:ℚ),(141623849/1000000000:ℚ)⟩,
  ⟨138,(8837/29904:ℚ),(19/200:ℚ),(149999789/1000000000:ℚ)⟩,
  ⟨139,(17519/59808:ℚ),(19/200:ℚ),(158810257/1000000000:ℚ)⟩,
  ⟨140,(4369/14952:ℚ),(19/200:ℚ),(161348767/1000000000:ℚ)⟩,
  ⟨141,(17321/59808:ℚ),(19/200:ℚ),(170906187/1000000000:ℚ)⟩,
  ⟨142,(2861/9968:ℚ),(19/200:ℚ),(180977091/1000000000:ℚ)⟩,
  ⟨143,(17011/59808:ℚ),(57/448:ℚ),(189227283/1000000000:ℚ)⟩,
  ⟨144,(301/1068:ℚ),(23/200:ℚ),(189227283/1000000000:ℚ)⟩]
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
theorem count : (rows.map (fun v=>(job v.idx).block.steps.length)).sum=92 := by decide +kernel
#print axioms paid
end
end K1Next.Wide.OddFees.ActualOdd565_8
