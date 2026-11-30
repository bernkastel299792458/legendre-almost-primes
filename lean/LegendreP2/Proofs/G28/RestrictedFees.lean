import LegendreP2.Proofs.G28.RestrictedData
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G28.TightData

/-! S7-00. Actual square tariffs on the 28 restricted-support blocks
with positive certified Gram increments and no unpaid marked term. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreInputs

private abbrev left : ℚ := 339*(13/25)
private abbrev mid : ℚ := (679/2)*(13/25)
private abbrev right : ℚ := 340*(13/25)

private def required (v : RestrictedWitness) (j : BlockJob) : Bool :=
  match j.model with
  | .square rad cut _ =>
    (decide (restrictedSlabOK rad cut left mid v.gain v.first ∧
      restrictedSlabOK rad cut mid right v.gain v.second)) &&
      j.block.steps.all (fun s => squareGramOK s rad v.gain (97/100))
  | _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem checked : ∀ i : Fin tightPlan.jobs.length,
    (restrictedWitness i).elim true (fun v => required v tightPlan.jobs[i]) = true := by
  decide +kernel

theorem tightRestrictedFees (h : PrimeEstimates) (sq : SelbergAPI)
    (i : Fin tightPlan.jobs.length) (v : RestrictedWitness) (hv : restrictedWitness i = some v)
    (rad cut : ℚ) (hm : tightPlan.jobs[i].model = .square rad cut 1)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) : SquareTariff tightRow s rad cut := by
  have good := checked i
  rw [hv] at good
  change required v tightPlan.jobs[i] = true at good
  unfold required at good
  rw [hm] at good
  simp only [Bool.and_eq_true] at good
  obtain ⟨hc, cells⟩ := good
  obtain ⟨first, second⟩ := of_decide_eq_true hc
  apply squareGram_tariff sq.full _ _ _ v.gain (97/100) _ (List.all_eq_true.mp cells s hs)
  intro ell ha hb
  have l : (left:ℝ) ≤ ell := by simpa [left] using ha
  have r : ell ≤ (right:ℝ) := by simpa [right] using hb
  by_cases m : ell ≤ (mid:ℝ)
  · exact restrictedSlab_lower h sq _ _ _ _ _ _ first ell l m
  · exact restrictedSlab_lower h sq _ _ _ _ _ _ second ell (le_of_not_ge m) r

end LegendreP2.Proofs.G28
