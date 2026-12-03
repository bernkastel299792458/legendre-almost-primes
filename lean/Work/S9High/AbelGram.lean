import LegendreP2.Proofs.G28.RestrictedPrice
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G13.FullGram

namespace LegendreP2.Proofs.S9AbelGram
open LegendreP2.Skeleton LegendreInputs Finset MeasureTheory intervalIntegral
open private mem_lt layer integrable_layer integral_layer from LegendreP2.Proofs.G28.RestrictedPrice
noncomputable section

/-- A strict prime-sum bound at both endpoints is enough for every subset. -/
private theorem subset_mass (S : Finset ℕ) {a b fee : ℝ} (hab : a ≤ b)
    (mass : LegendreInputs.Hleft (Real.exp b) - LegendreInputs.Hleft (Real.exp a) ≤ Real.log b - Real.log a + fee)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ Real.log b - Real.log a + fee := by
  have hsub : LegendreInputs.primesLT (Real.exp a) ⊆ LegendreInputs.primesLT (Real.exp b) := by
    intro p hp
    exact mem_lt.mpr ⟨(mem_lt.mp hp).1.trans_le (Real.exp_le_exp.mpr hab), (mem_lt.mp hp).2⟩
  have hs' : S ⊆ LegendreInputs.primesLT (Real.exp b) \ LegendreInputs.primesLT (Real.exp a) := by
    intro p hp
    obtain ⟨hp', lo, hi⟩ := hs p hp
    exact mem_sdiff.mpr ⟨mem_lt.mpr ⟨hi, hp'⟩, fun m => lo.not_gt (mem_lt.mp m).1⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) hs' (by intros; positivity)
  rw [sum_sdiff_eq_sub hsub] at bound
  change _ ≤ LegendreInputs.Hleft (Real.exp b) - LegendreInputs.Hleft (Real.exp a) at bound
  exact bound.trans mass

/-- Integration by parts with a one-sided strict-deltaBound error. -/
theorem weighted (S : Finset ℕ) (a b fee : ℝ) (ha0 : 0 < a) (hab : a ≤ b)
    (deltaBound : ∀ t ∈ Set.Icc a b, LegendreInputs.Hleft (Real.exp t) - LegendreInputs.Hleft (Real.exp a) ≤
      Real.log t - Real.log a + fee)
    (hs : ∀ p ∈ S, p.Prime ∧ Real.exp a ≤ p ∧ (p:ℝ) < Real.exp b) :
    (∑ p ∈ S, (b - Real.log p + 1.48) * (p:ℝ)⁻¹) ≤
      (b+1.48)*(Real.log b-Real.log a) - (b-a) + (b-a+1.48)*fee := by
  have axis (p : ℕ) (hp : p ∈ S) : a ≤ Real.log p ∧ Real.log p ≤ b := by
    obtain ⟨pr, lo, hi⟩ := hs p hp
    have e : 0 < (p:ℝ) := Nat.cast_pos.mpr pr.pos
    exact ⟨(Real.le_log_iff_exp_le e).mpr lo, ((Real.log_lt_iff_lt_exp e).mpr hi).le⟩
  have mono (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∑ p ∈ S, layer p t ≤ Real.log t - Real.log a + fee := by
    rw [show (∑ p ∈ S, layer p t) = ∑ p ∈ S.filter (fun p : ℕ => Real.log p < t), (p:ℝ)⁻¹
      by simp [sum_filter, layer]]
    apply subset_mass _ ht.1 (deltaBound t ht)
    intro p hp
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    obtain ⟨pr, lo, _⟩ := hs p hm
    exact ⟨pr, lo, (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr pr.pos)).mp hlt⟩
  have si : IntervalIntegrable (fun t => ∑ p ∈ S, layer p t) volume a b := by
    rw [show (fun t => ∑ p ∈ S, layer p t) = (∑ p ∈ S, layer p) from
      funext fun t => (Finset.sum_apply t S layer).symm]
    exact IntervalIntegrable.sum S (fun p _ => integrable_layer p a b)
  have hi := intervalIntegral.integral_mono_on hab si
    ((intervalIntegrable_log'.sub intervalIntegrable_const).add intervalIntegrable_const) mono
  rw [intervalIntegral.integral_finsetSum (fun p _ => integrable_layer p a b)] at hi
  rw [sum_congr rfl (fun p hp => integral_layer p (axis p hp).1 (axis p hp).2)] at hi
  rw [intervalIntegral.integral_add (intervalIntegrable_log'.sub intervalIntegrable_const) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const, integral_log] at hi
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  simp only [add_mul, sum_add_distrib, ← mul_sum]
  have hb := mul_le_mul_of_nonneg_left (subset_mass S hab (deltaBound b ⟨hab,le_rfl⟩) hs) (by norm_num : (0:ℝ) ≤ 1.48)
  nlinarith only [hi, hb]

/-- The divisor radius and prime cutoff can be rounded independently. -/
theorem paid {R C : ℕ} {a b fee full : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (hC : 1 < C) (hR : C ≤ R) (left : Real.exp a ≤ C) (right : (R:ℝ) ≤ Real.exp b)
    (base : full ≤ gram (gramSupport (R:ℝ) R))
    (deltaBound : ∀ t ∈ Set.Icc a b, LegendreInputs.Hleft (Real.exp t) - LegendreInputs.Hleft (Real.exp a) ≤
      Real.log t - Real.log a + fee) :
    full - (C:ℝ)/(C-1) * ((b+1.48)*(Real.log b-Real.log a)-(b-a)+(b-a+1.48)*fee) ≤
      gram (gramSupport (R:ℝ) C) := by
  let S := (range R).filter (fun p : ℕ => p.Prime ∧ C ≤ p)
  have hc : (1:ℝ) < C := by exact_mod_cast hC
  have r0 : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ (C:ℝ) ≤ p ∧ (p:ℝ) < R := by
    obtain ⟨h,pr,lo⟩ := mem_filter.mp hp
    exact ⟨pr,Nat.cast_le.mpr lo,Nat.cast_lt.mpr (mem_range.mp h)⟩
  have hpos : 0 ≤ (C:ℝ)/(C-1) := div_nonneg (by linarith) (by linarith)
  have localBound (p : ℕ) (hp : p ∈ S) :
      gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) / (p-1:ℝ) ≤
        (C:ℝ)/(C-1) * ((b - Real.log p + 1.48)*(p:ℝ)⁻¹) := by
    obtain ⟨pr, lo, hi⟩ := hs p hp
    have hp1 : (1 : ℝ) < p := hc.trans_le lo
    have hpr : (0 : ℝ) < p := by linarith
    have g := (G13.full_gram _ ((one_le_div hpr).mpr hi.le)).2.1
    rw [Real.log_div r0.ne' hpr.ne'] at g
    have logR : Real.log R ≤ b := by simpa only [Real.log_exp] using Real.log_le_log r0 right
    have g' := g.trans (show Real.log R - Real.log p + 1.48 ≤ b - Real.log p + 1.48 by linarith)
    have num : 0 ≤ b - Real.log p + 1.48 :=
      (show 0 ≤ gram (gramSupport ((R:ℝ)/p) ((R:ℝ)/p)) by unfold gram; positivity).trans g'
    have factor : 1/(p-1:ℝ) ≤ (C:ℝ)/(C-1) * (p:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpr, div_mul_eq_mul_div,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [lo]
    calc
      _ ≤ (b-Real.log p+1.48)/(p-1:ℝ) := div_le_div_of_nonneg_right g' (by linarith)
      _ ≤ _ := by simpa only [one_div, div_eq_mul_inv, one_mul, mul_left_comm, mul_assoc] using
                       mul_le_mul_of_nonneg_left factor num
  have debit := sum_le_sum localBound
  rw [← mul_sum] at debit
  have paid := debit.trans (mul_le_mul_of_nonneg_left (weighted S a b fee ha0 hab deltaBound (fun p hp => ⟨(hs _ hp).1,left.trans (hs _ hp).2.1,(hs _ hp).2.2.trans_le right⟩)) hpos)
  have restricted := G13.restricted_gram (R:ℝ) C hc (Nat.cast_le.mpr hR)
  exact (sub_le_sub base paid).trans (by simpa [S] using restricted)

#print axioms paid
end
end LegendreP2.Proofs.S9AbelGram
