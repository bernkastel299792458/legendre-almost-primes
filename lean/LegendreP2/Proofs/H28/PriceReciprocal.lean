import LegendreP2.Proofs.G28.PairBudget
import LegendreP2.Interval.Exp

/-! S7 §IV. Mertens with both boundary errors for a half-open marked
prime bin. The same reciprocal price also bounds its cardinality. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Interval Finset
noncomputable section

def recipPrice (a b L logRatio : ℚ) : ℚ :=
  logRatio + 1/(a*L)^3 + 1/(b*L)^3

theorem reciprocalBand (h : LegendreInputs.PrimeEstimates) (a b L t : ℚ)
    (ck : 0 < a ∧ a ≤ b ∧ 0 < L ∧ 11 ≤ a*L ∧
      b/a ≤ (expPoint 12 t).lo)
    (ell : ℝ) (lower : (L:ℝ) ≤ ell) (P : Finset ℕ)
    (mem : ∀ p ∈ P, p.Prime ∧ Real.exp (a*ell) ≤ p ∧ (p:ℝ) < Real.exp (b*ell)) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ (recipPrice a b L t:ℝ) ∧
      (P.card:ℝ) ≤ Real.exp (b*ell)*(recipPrice a b L t:ℝ) := by
  obtain ⟨ap,order,Lp,threshold,logbound⟩ := ck
  have aa : 0 < (a:ℝ) := by exact_mod_cast ap
  have ab : (a:ℝ) ≤ b := by exact_mod_cast order
  have bb : 0 < (b:ℝ) := aa.trans_le ab
  have lp : 0 < (L:ℝ) := by exact_mod_cast Lp
  have ep := lp.trans_le lower
  have alo : (a:ℝ)*L ≤ a*ell := mul_le_mul_of_nonneg_left lower aa.le
  have blo : (b:ℝ)*L ≤ b*ell := mul_le_mul_of_nonneg_left lower bb.le
  have aq : 11 ≤ (a:ℝ)*ell := (by exact_mod_cast threshold : (11:ℝ) ≤ a*L).trans alo
  have ordered := mul_le_mul_of_nonneg_right ab ep.le
  have ae := Real.exp_le_exp.mpr ordered
  have atLog := h.h11 _ (Real.exp_le_exp.mpr aq)
  have btLog := h.h11 _ (Real.exp_le_exp.mpr (aq.trans ordered))
  simp only [LegendreInputs.center,Real.log_exp] at atLog btLog
  have prime_mem {p : ℕ} {y : ℝ} : p ∈ LegendreInputs.primesLT y ↔ (p:ℝ)<y ∧ p.Prime := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil]
  have subset : LegendreInputs.primesLT (Real.exp (a*ell)) ⊆ LegendreInputs.primesLT (Real.exp (b*ell)) :=
    fun _ hp => prime_mem.mpr ⟨(prime_mem.mp hp).1.trans_le ae,(prime_mem.mp hp).2⟩
  have included : P ⊆ LegendreInputs.primesLT (Real.exp (b*ell)) \ LegendreInputs.primesLT (Real.exp (a*ell)) := by
    intro p pp
    obtain ⟨pr,l,u⟩ := mem p pp
    exact mem_sdiff.mpr ⟨prime_mem.mpr ⟨u,pr⟩,fun hit => l.not_gt (prime_mem.mp hit).1⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) included (by intros; positivity)
  rw [sum_sdiff_eq_sub subset] at sum
  change _ ≤ LegendreInputs.Hleft (Real.exp (b*ell))-LegendreInputs.Hleft (Real.exp (a*ell)) at sum
  have ratio := (Rat.cast_le (K := ℝ)).mpr logbound
  rw [Rat.cast_div] at ratio
  have diff := (Real.log_le_iff_le_exp (div_pos bb aa)).mpr (ratio.trans (expPoint_sound 12 t).1)
  simp only [Real.log_div bb.ne' aa.ne',Real.log_mul bb.ne' ep.ne',Real.log_mul aa.ne' ep.ne'] at diff atLog btLog
  have leftErr := one_div_le_one_div_of_le (pow_pos (mul_pos aa lp) 3)
    (pow_le_pow_left₀ (mul_pos aa lp).le alo 3)
  have rightErr := one_div_le_one_div_of_le (pow_pos (mul_pos bb lp) 3)
    (pow_le_pow_left₀ (mul_pos bb lp).le blo 3)
  have price : (∑ p ∈ P, (p:ℝ)⁻¹) ≤ (recipPrice a b L t:ℝ) := by
    unfold recipPrice
    push_cast
    linarith only [sum,(abs_le.mp atLog).1,(abs_le.mp btLog).2,diff,leftErr,rightErr]
  refine ⟨price, ?_⟩
  calc
    (P.card:ℝ) = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ P, Real.exp (b*ell)*(p:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p pp
      have pr : 0 < (p:ℝ) := by exact_mod_cast (mem p pp).1.pos
      simpa only [← div_eq_mul_inv] using (one_le_div pr).mpr (mem p pp).2.2.le
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left price (Real.exp_pos _).le

#print axioms reciprocalBand
end
end LegendreP2.Proofs.H28
