import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic

/-!
# Finite tails for the small-square charge

S1, WEIGHTS §3, (6) and (6a). The two decreasing summands are compared
with the drop of their tail integrals between successive integer arguments.
-/

namespace LegendreP2.Proofs.G07

open Finset Real

private theorem finite_tail (f F : ℝ → ℝ)
    (hf : ∀ x, Real.exp 1 ≤ x → 0 ≤ f x)
    (hF : ∀ x, Real.exp 1 ≤ x → 0 ≤ F x)
    (hanti : AntitoneOn f (Set.Ici (Real.exp 1)))
    (hd : ∀ x, Real.exp 1 ≤ x → HasDerivAt F (-f x) x)
    (S : Finset ℕ) (a : ℝ) (ha : Real.exp 1 ≤ a)
    (hS : ∀ p ∈ S, a + 1 ≤ (p : ℝ)) : ∑ p ∈ S, f p ≤ F a := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => simpa using hF a ha
  | insert p S hmin ih =>
    have hgap := hS p (Finset.mem_insert_self p S)
    have hp : a < (p : ℝ) := by linarith
    have hpdom := ha.trans hp.le
    have hrest := ih (p : ℝ) hpdom (fun q hq => by exact_mod_cast hmin q hq)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => -f x) hp
      (fun x hx => (hd x (ha.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (ha.trans hx.1.le))
    have hcd := ha.trans hc.1.le
    have hdecrease : f p ≤ f c := hanti hcd hpdom hc.2.le
    have hdrop := (eq_div_iff (sub_ne_zero.mpr hp.ne')).mp hslope
    rw [Finset.sum_insert (fun hm => (hmin p hm).false)]
    have hunit : 1 ≤ (p : ℝ) - a := by linarith
    have hmass := mul_le_mul_of_nonneg_left hunit (hf c hcd)
    linarith

/-- The unweighted reciprocal-square tail in S1 (6). -/
theorem square_recip_tail (S : Finset ℕ) (z : ℝ) (hz : Real.exp 1 ≤ z - 1)
    (hS : ∀ p ∈ S, z ≤ (p : ℝ)) : ∑ p ∈ S, 1 / (p : ℝ)^2 ≤ 1 / (z - 1) := by
  apply finite_tail (fun x => 1 / x^2) (fun x => 1 / x) _ _ _ _ S (z - 1) hz
  · simpa using hS
  · intro x hx
    positivity
  · intro x hx
    exact (one_div_pos.mpr ((Real.exp_pos 1).trans_le hx)).le
  · intro x hx y hy hxy
    have hxpos := (Real.exp_pos 1).trans_le hx
    exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) (by gcongr)
  · intro x hx
    have hxpos := (Real.exp_pos 1).trans_le hx
    convert! (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hxpos.ne' using 1 <;>
      simp only [id_eq] <;> ring

/-- The logarithmic reciprocal-square tail in S1 (6a). -/
theorem square_log_tail (S : Finset ℕ) (z : ℝ) (hz : Real.exp 1 ≤ z - 1)
    (hS : ∀ p ∈ S, z ≤ (p : ℝ)) :
    ∑ p ∈ S, (Real.log p)^2 / (p : ℝ)^2 ≤
      ((Real.log (z - 1))^2 + 2 * Real.log (z - 1) + 2) / (z - 1) := by
  apply finite_tail (fun x => (Real.log x)^2 / x^2)
    (fun x => ((Real.log x)^2 + 2 * Real.log x + 2) / x) _ _ _ _ S (z - 1) hz
  · simpa using hS
  · intro x hx
    positivity
  · intro x hx
    have hxpos := (Real.exp_pos 1).trans_le hx
    apply div_nonneg _ hxpos.le
    nlinarith [sq_nonneg (Real.log x + 1)]
  · intro x hx y hy hxy
    have hypos := (Real.exp_pos 1).trans_le hy
    have hylog : 0 ≤ Real.log y := Real.log_nonneg <|
      (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hy
    simpa only [div_pow] using
      pow_le_pow_left₀ (div_nonneg hylog hypos.le) (Real.log_div_self_antitoneOn hx hy hxy) 2
  · intro x hx
    have hxpos := (Real.exp_pos 1).trans_le hx
    have hlog := Real.hasDerivAt_log hxpos.ne'
    convert! (((hlog.pow 2).add (hlog.const_mul 2)).add_const 2).div
      (hasDerivAt_id x) hxpos.ne' using 1 <;>
      simp only [id_eq, Pi.add_apply, Pi.pow_apply] <;> field_simp [hxpos.ne'] <;> ring

end LegendreP2.Proofs.G07
