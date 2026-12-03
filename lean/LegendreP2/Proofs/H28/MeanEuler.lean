import LegendreP2.Proofs.H28.MeanAxis
import LegendreP2.Proofs.H28.MomentEuler

/-! S7 JOINT_PROOF §IV. The correction from the zeroth-moment Euler
product to the squared totient ratio has a cubic local denominator. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

private def correction (p : ℕ) : ℝ := 1/((p:ℝ)*(p-1)^2)

private theorem reciprocalTail (T : Finset ℕ) (large : ∀ p ∈ T, 31 < p) :
    (∑ p ∈ T, correction p) ≤ 1/31^2 := by
  let N := max 31 (T.sup id)
  let f := fun p : ℕ => 1/((p:ℝ)*(p-1))
  have hN : 31 ≤ N := le_max_left _ _
  have inc : T ⊆ Ioc 31 N := fun p hp => mem_Ioc.mpr
    ⟨large p hp,(le_sup (f:=id) hp).trans (le_max_right ..)⟩
  have sumcap : (∑ p ∈ Ioc 31 N, f p) ≤ 1/31 := by
    calc
      _ = ∑ i ∈ Ico 31 N, f (i+1) := by
        rw [← Ico_add_one_add_one_eq_Ioc]
        exact (sum_Ico_add' f 31 N 1).symm
      _ = ∑ i ∈ Ico 31 N, ((-1:ℝ)/(i+1:ℕ)-(-1:ℝ)/i) := by
        apply sum_congr rfl
        intro i hi
        have low : 31 ≤ i := (mem_Ico.mp hi).1
        have ip : (0:ℝ) < i := by exact_mod_cast (show 0 < i from by omega)
        simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
        field_simp <;> ring
      _ = (-1:ℝ)/N-(-1:ℝ)/31 := sum_Ico_sub (fun i : ℕ => (-1:ℝ)/i) hN
      _ ≤ _ := by
        have h : (-1:ℝ)/N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg N)
        exact (sub_le_sub_right h _).trans_eq (by norm_num)
  have small : (∑ p ∈ T, f p) ≤ ∑ p ∈ Ioc 31 N, f p :=
    sum_le_sum_of_subset_of_nonneg inc (fun p hp _ => by
      have big : (31:ℝ) < p := by exact_mod_cast (mem_Ioc.mp hp).1
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
  calc
    _ ≤ ∑ p ∈ T, f p*(1/31) := by
      apply sum_le_sum
      intro p hp
      have big : (31:ℝ) ≤ (p:ℝ)-1 := by
        have h : (32:ℝ) ≤ p := by exact_mod_cast large p hp
        linarith
      have eq : correction p = f p*(1/((p:ℝ)-1)) := by
        dsimp [correction,f]
        rw [one_div_mul_one_div,pow_two,mul_assoc]
      rw [eq]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) big)
        (div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith)))
    _ ≤ _ := by rw [← sum_mul]; nlinarith only [small.trans sumcap]

private theorem correctionBound (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p) :
    (∏ p ∈ T, (1+correction p)) ≤ 100215/100000 := by
  have positive (p : ℕ) : 0 ≤ correction p := by unfold correction; positivity
  have inc : T.filter (· ≤ 31) ⊆ {13,17,19,23,29,31} := by
    intro p hp
    obtain ⟨h,hi⟩ := mem_filter.mp hp
    obtain ⟨prime,lo⟩ := pr p h
    interval_cases p <;> norm_num at *
  have head := sum_le_sum_of_subset_of_nonneg (f:=correction) inc (fun p _ _ => positive p)
  have short : (∑ p ∈ ({13,17,19,23,29,31}:Finset ℕ), correction p) ≤ 0.001097 := by
    norm_num [correction]
  have tail := reciprocalTail (T.filter (fun p => ¬p ≤ 31)) (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  apply (Real.prod_one_add_le_exp_sum T positive).trans
  apply (Real.exp_le_exp.mpr (show (∑ p ∈ T, correction p) ≤ (214/100000:ℝ) from ?_)).trans
    (le_of_lt (by interval_cert 48 20))
  rw [← sum_filter_add_sum_filter_not T (fun p => p ≤ 31) correction]
  linarith only [head.trans short,tail]

private theorem aboveEleven (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p) :
    (∏ p ∈ T, (1+totientExcess p/p)) ≤ (10491/10000)*(100215/100000) := by
  have term (p : ℕ) (hp : p ∈ T) : 1+totientExcess p/p ≤
      (1+2/((p:ℝ)-1)/p)*(1+correction p) := by
    have h : (1:ℝ)<p := by exact_mod_cast (pr p hp).1.one_lt
    have e : totientExcess p/(p:ℝ) = 2/((p:ℝ)-1)/p + correction p := by
      unfold totientExcess primeRatio correction
      field_simp <;> ring
    rw [e]; unfold correction
    have h1 : 0 < (p:ℝ)-1 := by linarith
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 2/((p:ℝ)-1)/p)
      (by positivity : 0 ≤ 1/((p:ℝ)*(p-1)^2))]
  apply (prod_le_prod₀ (fun p hp => ?_) term).trans
  · rw [prod_mul_distrib]
    exact mul_le_mul (eulerLinear T pr) (correctionBound T pr)
      (prod_nonneg (fun p _ => by unfold correction; positivity)) (by norm_num)
  · have gt : (1:ℝ)<p := by exact_mod_cast (pr p hp).1.one_lt
    have rat : 1 ≤ primeRatio p := by unfold primeRatio; rw [one_le_div (by linarith)]; linarith
    have ex : 0 ≤ totientExcess p := by unfold totientExcess; nlinarith [sq_nonneg (primeRatio p-1)]
    positivity

theorem meanEulerBound (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 7 < p) :
    (∏ p ∈ T, (1+totientExcess p/p)) ≤ 1.0715 := by
  have big (p : ℕ) (hp : p ∈ T.erase 11) : p.Prime ∧ 11 < p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨prime,small⟩ := pr p mem
    refine ⟨prime,?_⟩
    by_contra! h
    interval_cases p <;> norm_num at *
  have hi := aboveEleven _ big
  by_cases h : 11 ∈ T
  · rw [← mul_prod_erase _ _ h]
    have one : 1+totientExcess 11/(11:ℝ) = 1121/1100 := by norm_num [totientExcess,primeRatio]
    change (1+totientExcess 11/(11:ℝ))*_ ≤ _
    rw [one]
    linarith only [hi]
  · rw [erase_eq_of_notMem h] at hi
    linarith only [hi]

#print axioms meanEulerBound
end
end LegendreP2.Proofs.H28
