import LegendreP2.Proofs.H27b.RootWindow
import LegendreP2.Proofs.G27.ClosedHalfBox
import LegendreP2.Proofs.G27.ShellGeometric
import Mathlib.Analysis.Complex.ExponentialBounds

/-! S5 ASSEMBLY §4, dyadic prime axis. The finite geometric numerator
uses the bottom of the actual prime interval and works for arbitrarily
many shells at large logarithmic lengths. -/
noncomputable section
namespace LegendreP2.Proofs.H27b.Tail
open LegendreP2.Proofs.G27 LegendreP2.Skeleton Finset

theorem denTop_pow {V p : ℝ} (hV : 0 ≤ V) (j : ℕ) :
    (denTop V j)^p = V^p*((2:ℝ)^(-p))^j := by
  unfold denTop
  rw [Real.div_rpow hV (by positivity),
    ← Real.rpow_pow_comm (by norm_num : (0:ℝ)≤2) p j,
    Real.rpow_neg (by norm_num), inv_pow, div_eq_mul_inv]

theorem finite_shell_powers {W V p : ℝ} (hW : 0 ≤ W) (hWV : W ≤ V) (hp : 0 < p)
    (E : Finset ℕ) (hE : ∀ j ∈ E, W ≤ denTop V j) :
    (∑ j ∈ E, (denTop V j)^p) ≤
      (V^p-(2:ℝ)^(-p)*W^p)/(1-(2:ℝ)^(-p)) := by
  let z := (2:ℝ)^(-p)
  have hz : 0 ≤ z := Real.rpow_nonneg (by norm_num) _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hV := hW.trans hWV
  have hVp := Real.rpow_nonneg hV p
  by_cases ne : E.Nonempty
  · let j := E.max' ne
    have hj : j ∈ E := E.max'_mem ne
    have sub : E ⊆ range (j+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (E.le_max' i hi))
    have lower := Real.rpow_le_rpow hW (hE j hj) hp.le
    rw [denTop_pow hV] at lower
    have series := geom_sum_mul z (j+1)
    have hsum : (∑ i ∈ E, (denTop V i)^p) ≤ V^p*(∑ i ∈ range (j+1), z^i) := by
      simp_rw [denTop_pow hV, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => pow_nonneg hz i)) hVp
    apply hsum.trans
    apply (le_div_iff₀ (sub_pos.mpr hz1)).mpr
    dsimp only [z] at lower ⊢
    change W^p ≤ V^p*z^j at lower
    rw [pow_succ] at series
    nlinarith only [congrArg (fun x : ℝ => V^p*x) series, mul_le_mul_of_nonneg_left lower hz]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    apply div_nonneg _ (sub_nonneg.mpr hz1.le)
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (Real.rpow_nonneg hW _) hz1.le).trans
      (Real.rpow_le_rpow hW hWV hp.le))

theorem prime_shells_from (pe : LegendreInputs.PrimeEstimates) {t₀ t₁ left L : ℝ}
    (hleft : 0 < left) (hL : left ≤ L) (ht : 24 ≤ left*t₀) (h₀₁ : t₀ ≤ t₁)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Real.exp (t₀*L) ≤ p ∧ (p:ℝ) ≤ Real.exp (t₁*L)) :
    let V := Real.exp (t₁*L)
    let W := Real.exp (t₀*L)
    let b := left*t₀-7/10
    let ρ := 1/(2*b)+(42/100)/b^3
    let E := P.image (denShell V)
    (∀ j ∈ E, 2 ≤ denTop V j ∧ W ≤ denTop V j ∧
      ((denSlice P V j).card : ℝ) ≤ ρ*denTop V j) ∧
      (∑ j ∈ E, ((denSlice P V j).card : ℝ)) ≤ 2*ρ*V := by
  dsimp only
  let V := Real.exp (t₁*L)
  let W := Real.exp (t₀*L)
  let b := left*t₀-7/10
  let ρ := 1/(2*b)+(42/100)/b^3
  let E := P.image (denShell V)
  have hb : 23 ≤ b := by dsimp [b]; linarith
  have hr : 0 ≤ ρ := by
    have : 0 < b := by linarith
    dsimp only [ρ]
    positivity
  have ht₀ : 0 ≤ t₀ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ left*t₀) hleft
  have htL := mul_le_mul_of_nonneg_left hL ht₀
  have hWV : W ≤ V := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₀₁ (hleft.le.trans hL))
  have loc {j : ℕ} {p : ℕ} (h : p ∈ denSlice P V j) :
      p.Prime ∧ denTop V j/2 < (p:ℝ) ∧ (p:ℝ) ≤ denTop V j := by
    obtain ⟨hm, eq⟩ := mem_filter.mp h
    obtain ⟨pr, _, hu⟩ := hP p hm
    exact ⟨pr, eq ▸ denShell_spec pr.pos hu⟩
  have facts (j : ℕ) (hj : j ∈ E) :
      2 ≤ denTop V j ∧ W ≤ denTop V j ∧ ((denSlice P V j).card : ℝ) ≤ ρ*denTop V j := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hj
    have hs := loc (p := p) (j := j) (mem_filter.mpr ⟨hp,he⟩)
    have h2 : 2 ≤ denTop V j := (show (2:ℝ) ≤ p by exact_mod_cast hs.1.two_le).trans hs.2.2
    have hw : W ≤ denTop V j := (hP p hp).2.1.trans hs.2.2
    have hlog := Real.log_le_log (by positivity : 0 < W) hw
    change Real.log (Real.exp _) ≤ _ at hlog
    rw [Real.log_exp] at hlog
    have hlog' : b ≤ Real.log (denTop V j/2) := by
      rw [Real.log_div (by linarith) (by norm_num)]
      dsimp [b]
      linarith only [hlog,htL,Real.log_two_lt_d9]
    exact ⟨h2,hw,(halfBoxClosed pe.halfBox (by linarith) hb hlog' _ (fun _ h => loc h)).trans_eq
      (mul_comm _ _)⟩
  refine ⟨facts, ?_⟩
  calc
    _ ≤ ∑ j ∈ E, ρ*denTop V j := sum_le_sum (fun j hj => (facts j hj).2.2)
    _ = ρ*(∑ j ∈ E, denTop V j) := (mul_sum ..).symm
    _ ≤ ρ*((V-(1/2)*W)/(1-1/2)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      simpa [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), W] using finite_shell_powers (Real.exp_pos _).le hWV (by norm_num : 0 < (1:ℝ))
        E (fun j hj => (facts j hj).2.1)
    _ ≤ _ := by
      change ρ*((V-(1/2)*W)/(1-1/2)) ≤ 2*ρ*V
      have hW : 0 ≤ W := (Real.exp_pos _).le
      rw [show ρ*((V-(1/2)*W)/(1-1/2)) = 2*ρ*V-ρ*W by ring]
      exact sub_le_self _ (mul_nonneg hr hW)

theorem prime_shells (pe : LegendreInputs.PrimeEstimates) {t₀ t₁ L : ℝ}
    (hL : 950 ≤ L) (ht : 24 ≤ 950*t₀) (h₀₁ : t₀ ≤ t₁)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Real.exp (t₀*L) ≤ p ∧ (p:ℝ) ≤ Real.exp (t₁*L)) :
    let V := Real.exp (t₁*L)
    let W := Real.exp (t₀*L)
    let b := 950*t₀-7/10
    let ρ := 1/(2*b)+(42/100)/b^3
    let E := P.image (denShell V)
    (∀ j ∈ E, 2 ≤ denTop V j ∧ W ≤ denTop V j ∧
      ((denSlice P V j).card : ℝ) ≤ ρ*denTop V j) ∧
      (∑ j ∈ E, ((denSlice P V j).card : ℝ)) ≤ 2*ρ*V :=
  prime_shells_from pe (by norm_num : 0 < (950:ℝ)) hL ht h₀₁ P hP

end LegendreP2.Proofs.H27b.Tail
