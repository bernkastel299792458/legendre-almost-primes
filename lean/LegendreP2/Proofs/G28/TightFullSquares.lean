import LegendreP2.Proofs.G28.FullGramSlab
import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G28.TightData

/-! S7 EXTENSION_PROOF §IV. For all 27 full-support Fourier squares
of [339,340], certify the normalized Gram slope on both logarithmic
half-windows, then pay the registered height at every real outer prime. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

abbrev TightFullIndex (i : ℕ) : Prop := (55 ≤ i ∧ i < 64) ∨ (90 ≤ i ∧ i < 108)

private def gainNumerator : ℕ → ℕ
  | 62 => 73655339
  | 63 => 74580377
  | 90 => 75331626
  | 91 => 75330264
  | 92 => 75328662
  | 93 => 75325494
  | 94 => 75321101
  | 95 => 75317540
  | 96 => 75315108
  | 97 => 75309657
  | 98 => 75299618
  | 99 => 75292622
  | 100 => 75284393
  | 101 => 75270959
  | 102 => 75244057
  | 103 => 75221635
  | 104 => 75201927
  | 105 => 75178920
  | 106 => 75150678
  | 107 => 75106288
  | _ => 73647728

private def slabStart : ℚ := 339*(13/25)
private def slabMid : ℚ := (679/2)*(13/25)
private def slabEnd : ℚ := 340*(13/25)
private def trialExp (r a : ℚ) : ℚ := (⌊1000*r*a/3⌋ : ℚ)/1000

private def checkJob (j : BlockJob) (g : ℚ) : Bool :=
  match j.model with
  | .square r c share =>
    decide (r = c ∧ share = 1 ∧
      gramSlabOK r slabStart slabMid (trialExp r slabStart) g = true ∧
      gramSlabOK r slabMid slabEnd (trialExp r slabMid) g = true ∧
      j.block.steps.all (fun s => squareGramOK s r g (985/1000)) = true)
  | _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fullRows_checked : ∀ i : Fin tightPlan.jobs.length,
    TightFullIndex i.val →
    checkJob tightPlan.jobs[i] ((gainNumerator i.val : ℚ)/10^10) = true := by decide +kernel

/-- The 557 frozen fees in the two index intervals, for all n and all q.
Only the original G13 full Gram theorem is required. -/
theorem tightFullSquareFees (full : type_of% full_gram) (i : Fin tightPlan.jobs.length)
    (hi : TightFullIndex i.val) (rad cut : ℚ)
    (hmodel : tightPlan.jobs[i].model = .square rad cut 1)
    (s : AbelStep) (hs : s ∈ tightPlan.jobs[i].block.steps) :
    SquareTariff tightRow s rad cut := by
  let g := (gainNumerator i.val : ℚ)/10^10
  have checked : checkJob tightPlan.jobs[i] g = true := fullRows_checked i hi
  simp only [checkJob, hmodel, decide_eq_true_eq] at checked
  obtain ⟨heq, _, left, right, fees⟩ := checked
  subst cut
  apply squareGram_tariff full s rad rad g (985/1000) _ (List.all_eq_true.mp fees _ hs)
  intro ell he he'
  let R := Real.exp ((rad:ℝ)*ell)
  have hr' : 0 < (rad:ℝ) := by
    have H := (of_decide_eq_true (List.all_eq_true.mp fees _ hs)).1
    have HH := Rat.cast_le (K := ℝ) |>.mpr H
    push_cast at HH
    linarith
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (mul_pos hr' (by linarith only [he]))
  have hl : Real.log R = (rad:ℝ)*ell := Real.log_exp _
  have hss : (slabStart:ℝ) = 339*(13/25) := by norm_num [slabStart]
  have hse : (slabEnd:ℝ) = 340*(13/25) := by norm_num [slabEnd]
  rw [← hss] at he
  rw [← hse] at he'
  by_cases hmid : ell ≤ (slabMid:ℝ)
  · exact gramSlab_lower full _ _ _ _ _ left R ell hR hl he hmid
  · exact gramSlab_lower full _ _ _ _ _ right R ell hR hl (le_of_not_ge hmid) he'

#print axioms tightFullSquareFees
end LegendreP2.Proofs.G28
