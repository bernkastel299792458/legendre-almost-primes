import LegendreP2.Proofs.G15.Period
import LegendreP2.Interval.Tactic

/-! S7 JOINT_PROOF §V. The harmonic sum on integers coprime to 210
has intercept one and logarithmic slope 8/35, including the small cutoffs. -/
namespace LegendreP2.Proofs.H28
open Finset
noncomputable section

def coprimeHarmonic (n : ℕ) : ℝ :=
  ∑ i ∈ Ioc 0 n, if i.Coprime 210 then 1/(i:ℝ) else 0

private def density : ℝ := 8/35
private def excess : ℝ := 53/35
private def count (n : ℕ) : ℝ := G15.coprimePrefix n

private theorem affineCount (n : ℕ) : count n ≤ density*n+excess := by
  have h : (35:ℝ)*G15.coprimePrefix n ≤ 8*n+53 := by exact_mod_cast (G15.coprimePrefix_band n).1
  unfold count density excess
  linarith

private theorem logIncrement (x : ℝ) (p : 0 < x) : 1/(x+1) ≤ Real.log (x+1)-Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < x+1) p)
  rw [Real.log_div (by linarith) p.ne', inv_div] at h
  convert h using 1 <;> field_simp <;> ring

private theorem step (n : ℕ) (p : 0 < n) :
    coprimeHarmonic (n+1)+(excess-count (n+1))/(n+1) =
    coprimeHarmonic n+(excess-count n)/n + (count n-excess)/((n:ℝ)*(n+1)) := by
  unfold coprimeHarmonic count
  rw [sum_Ioc_succ_top (Nat.zero_le _),G15.coprimePrefix]
  push_cast
  have h : (0:ℝ) < n := by exact_mod_cast p
  split <;> simp_all <;> field_simp <;> ring

private theorem invariant (n : ℕ) (lo : 5 ≤ n) :
    coprimeHarmonic n+(excess-count n)/n ≤ 1-density+density*Real.log n := by
  induction n,lo using Nat.le_induction with
  | base =>
    have start : coprimeHarmonic 5 = 1 := by norm_num [coprimeHarmonic,Finset.sum_Ioc_succ_top]
    have c : G15.coprimePrefix 5 = 1 := by decide
    have log5 : (3/2:ℝ) ≤ Real.log 5 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (le_of_lt (by interval_cert 20 9))
    rw [start]; unfold count density excess; rw [c]; push_cast; linarith
  | succ n lo ih =>
    have p : 0 < n := by omega
    have realp : (0:ℝ)<n := by exact_mod_cast p
    have d0 : 0 ≤ density := by norm_num [density]
    have upper : (count n-excess)/((n:ℝ)*(n+1)) ≤ density/(n+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr (affineCount n)) (by positivity : (0:ℝ)≤n+1)]
    have more := mul_le_mul_of_nonneg_left (logIncrement n realp) d0
    push_cast
    rw [step n p]
    linarith only [ih,upper,show density/(n+1) ≤ density*(Real.log (n+1)-Real.log n) by
      simpa only [div_eq_mul_inv,one_mul] using more]

theorem coprimeHarmonic_le (n : ℕ) (p : 0 < n) :
    coprimeHarmonic n ≤ 1+(8/35)*Real.log n := by
  by_cases lo : 5 ≤ n
  · have h := invariant n lo
    have lower : -density ≤ (excess-count n)/n := by
      rw [le_div_iff₀ (by exact_mod_cast p)]
      linarith only [affineCount n]
    change coprimeHarmonic n ≤ 1+density*Real.log n
    linarith
  · have small : coprimeHarmonic n = 1 := by
      interval_cases n <;> norm_num [coprimeHarmonic,Finset.sum_Ioc_succ_top]
    have logn := Real.log_nonneg (by exact_mod_cast p : (1:ℝ) ≤ n)
    rw [small]; linarith

#print axioms coprimeHarmonic_le
end
end LegendreP2.Proofs.H28
