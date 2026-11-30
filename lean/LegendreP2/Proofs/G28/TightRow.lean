import LegendreP2.Proofs.G28.SquareCells
import LegendreP2.Proofs.G28.Amount
import LegendreP2.Proofs.G28.TightCheck
import LegendreP2.Proofs.G28.TightWheel

/-! U2t-S7-00. On [339,340] the plan and its constants are fixed. Discharge
the geometry of all full Fourier squares and the prices of blocks 168–174. The
remaining per-prime prices and whole-block fees are explicit premises. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

private def squareDomain (j : BlockJob) : Bool :=
  match j.block.method, j.model with
  | .fourierSquare, .square rad cut share =>
    decide (share = 1) && j.block.steps.all (fun s => squareCellOK tightRow s rad cut)
  | .fourierSquare, _ => false
  | _, _ => true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem domains_checked : tightPlan.jobs.all squareDomain = true := by decide +kernel

theorem tightSquareDomain (j : BlockJob) (hj : j ∈ tightPlan.jobs)
    (hm : j.block.method = .fourierSquare) :
    ∃ rad cut, j.model = .square rad cut 1 ∧
      ∀ s ∈ j.block.steps, squareCellOK tightRow s rad cut = true := by
  have pass := List.all_eq_true.mp domains_checked j hj
  cases he : j.model with
  | pointwise => simp [squareDomain, hm, he] at pass
  | oddTree lev cut first => simp [squareDomain, hm, he] at pass
  | square rad cut share =>
    simp only [squareDomain, hm, he, Bool.and_eq_true, decide_eq_true_eq] at pass
    exact ⟨rad, cut, by rw [pass.1], List.all_eq_true.mp pass.2⟩

theorem tightDegree : tightRow.DegreeOK := by
  have hpow : (2:ℝ)^100 ≤ Real.exp (339/2) := by
    calc
      _ ≤ (Real.exp 1)^100 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2^100) hpow
  unfold BandRow.DegreeOK
  rw [show tightRow.lo = 339 by rfl, show tightRow.eps = 1/10^24 by rfl]
  push_cast
  rw [neg_div, Real.exp_neg, ← one_div]
  linarith only [he]

def TightSquareFees : Prop :=
  ∀ (i : Fin tightPlan.jobs.length) (rad cut : ℚ),
    tightPlan.jobs[i].model = .square rad cut 1 →
      ∀ s ∈ tightPlan.jobs[i].block.steps, SquareTariff tightRow s rad cut

def TightOtherPrices : Prop :=
  ∀ i : Fin tightPlan.jobs.length, i.val < 168 →
    tightPlan.jobs[i].block.method ≠ .fourierSquare →
      ∀ s ∈ tightPlan.jobs[i].block.steps, PrimeHeightJob tightRow tightPlan.jobs[i] s

set_option maxRecDepth 10000 in
theorem tightRegistration (sq : SelbergAPI) (geometry : type_of% band_geometry)
    (fees : TightSquareFees) (other : TightOtherPrices)
    (square : SquareOscillations tightRow tightPlan) (tree : TreeOscillations tightRow tightPlan) :
    NegativeRegistration tightRow tightPlan := by
  apply registerRow _ _ tightPlan_check _ square tree
  intro method i _ k
  have hs := List.getElem_mem (l := tightPlan.jobs[i].block.steps) k.isLt
  by_cases early : i.val < 168
  · by_cases hm : tightPlan.jobs[i].block.method = .fourierSquare
    · obtain ⟨rad, cut, hmodel, ok⟩ := tightSquareDomain _ (List.getElem_mem i.isLt) hm
      apply squareCell_price sq _ _ _ _ _ hmodel (ok _ hs) _ _ (fees i _ _ hmodel _ hs)
      · exact fun n hn hc => (geometry tightRow n hn hc (by decide +kernel) tightDegree).1
      · rw [show tightRow.delta = 0 by decide]; norm_num
    · exact other i early hm _ hs
  · exact tightLateWheel_prices i (Nat.le_of_not_gt early) _ hs

theorem tightDebit (h : LegendreInputs.PrimeEstimates) (sq : SelbergAPI)
    (geometry : type_of% band_geometry) (knots : type_of% highKnotSound)
    (block : type_of% block_of_signed) (combine : type_of% combineOuter) (abel : type_of% freezeAbel)
    (fees : TightSquareFees) (other : TightOtherPrices)
    (square : SquareOscillations tightRow tightPlan) (tree : TreeOscillations tightRow tightPlan)
    (n : ℕ) (hn : 1 ≤ n) (hc : tightRow.Contains (logX n)) :
    negativeTotal n tightRow.delta (tightRow.kernel n) ≤ tightRow.unitMass n *
      ((75736586368503372859638375629 / 25000000000000000000000000000 : ℚ) : ℝ) := by
  have ha : tightRow.Admissible := by decide +kernel
  have hg := geometry tightRow n hn hc ha tightDegree
  rw [← tightPlan_amount]
  exact negativeTotal_le_amount knots block combine abel h _ ha _
    (tightRegistration sq geometry fees other square tree) n hn hc hg.1.base hg.2.2.le

#print axioms tightSquareDomain
#print axioms tightRegistration
#print axioms tightDebit

end LegendreP2.Proofs.G28
