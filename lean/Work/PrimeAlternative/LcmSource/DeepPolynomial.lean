import LegendreP2.Proofs.H28.HarmonicPowers
import PrimeAlternative.LcmSource.RankinConvolution

/-! S7 EXTENSION_PROOF, finite deep lcm boxes. Keep the logarithmic
density of the coprime divisor variable in all eight harmonic sums. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

def deepPoly (k : ℕ) (y : ℝ) :=
  ∑ i ∈ range (k+1), (k.choose i:ℝ)*((8/35*y)^i/i.factorial)

private theorem polyPos (k : ℕ) {y : ℝ} (yp : 0 ≤ y) : 0 ≤ deepPoly k y :=
  sum_nonneg (fun _ _ => by positivity)

private theorem oneHarmonicStep (k N : ℕ) (y : ℝ) (yp : 0 ≤ y) (bound : (N:ℝ) ≤ Real.exp y) :
    (∑ n ∈ Ioc 0 N, if n.Coprime 210 then deepPoly k (y-Real.log n)/n else 0) ≤ deepPoly (k+1) y := by
  let C := fun i : ℕ => (k.choose i:ℝ)*(8/35)^i/i.factorial
  have expand (n : ℕ) :
      (if n.Coprime 210 then deepPoly k (y-Real.log n)/n else 0) =
      ∑ i ∈ range (k+1), C i*(if n.Coprime 210 then (y-Real.log n)^i/n else 0) := by
    by_cases cop : n.Coprime 210
    · simp only [if_pos cop,deepPoly,sum_div,C,mul_pow]
      exact sum_congr rfl (fun i _ => by ring)
    · simp only [if_neg cop,mul_zero,sum_const_zero]
  calc
    _ = ∑ i ∈ range (k+1), C i*harmonicPower N i y := by
      simp only [expand,harmonicPower,mul_sum]
      rw [sum_comm]
    _ ≤ ∑ i ∈ range (k+1), C i*(y^i+(8/35)/(i+1:ℝ)*y^(i+1)) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (harmonicPower_le N i y yp bound) (by dsimp [C]; positivity)
    _ = _ := by
      unfold deepPoly
      rw [sum_choose_succ_mul (fun i _ => (8/35*y)^i/(i.factorial:ℝ)) k,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [C]
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,mul_pow,mul_pow]
      simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
      ring

theorem primePowerPrefix (w : ℕ → ℚ) (cap : ℚ) (cp : 0 ≤ cap)
    (base : ∀ n : ℕ, classPrefix w n ≤ cap*n) (k : ℕ)
    (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ p.Coprime 210)
    (N : ℕ) (y : ℝ) (yp : 0 ≤ y) (bound : (N:ℝ) ≤ Real.exp y) :
    weightedPrefix (wheelMix w) (fun _ => (k:ℝ)) T N ≤ (cap:ℝ)*N*deepPoly k y := by
  have creal : 0 ≤ (cap:ℝ) := by exact_mod_cast cp
  induction k generalizing T N y with
  | zero =>
    simp only [weightedPrefix,primeProduct,Nat.cast_zero,ite_self,add_zero,prod_const_one,mul_one,
      deepPoly,Nat.zero_add,range_one,sum_singleton,Nat.choose_zero_right,Nat.cast_one,pow_zero,
      Nat.factorial_zero,div_one,one_mul,mul_one,wheelMix_prefix]
    exact_mod_cast base N
  | succ k ih =>
    have eq : (fun _ : ℕ => ((k+1:ℕ):ℝ)) = (fun _ => 1+(k:ℝ)) := by funext; push_cast; ring
    rw [eq,expandRankinPrefix w (fun _ => (k:ℝ)) T pr N]
    let F := fun d : ℕ => deepPoly k (y-Real.log d)/d
    have subBound (d : ℕ) (dp : 0 < d) (dl : d ≤ N) : Real.log d ≤ y :=
      (Real.log_le_iff_le_exp (by exact_mod_cast dp)).mpr ((by exact_mod_cast dl : (d:ℝ) ≤ N).trans bound)
    have loc (U : Finset ℕ) (hu : U ∈ T.powerset) :
        weightedPrefix (wheelMix w) (fun _ => (k:ℝ)) (T \ U) (N/primeSubsetProduct U) ≤
        if primeSubsetProduct U ≤ N then (cap:ℝ)*N*F (primeSubsetProduct U) else 0 := by
      let d := primeSubsetProduct U
      have dp : 0<d := prod_pos (fun p hp => (pr p (mem_powerset.mp hu hp)).1.pos)
      have dreal : 0 < (d:ℝ) := by exact_mod_cast dp
      have hi : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
        rw [le_div_iff₀ dreal]; exact_mod_cast Nat.div_mul_le_self N d
      by_cases dl : primeSubsetProduct U ≤ N
      · rw [if_pos dl]
        have lo := sub_nonneg.mpr (subBound d dp dl)
        have cut : ((N/d:ℕ):ℝ) ≤ Real.exp (y-Real.log d) := by
          rw [Real.exp_sub,Real.exp_log dreal]
          exact hi.trans (div_le_div_of_nonneg_right bound dreal.le)
        exact (ih (T \ U) (fun p hp => pr p (mem_sdiff.mp hp).1) (N/d) (y-Real.log d) lo cut).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi creal) (polyPos _ lo)).trans_eq
          (by dsimp only [F,d]; ring))
      · simp [dl,Nat.div_eq_of_lt (lt_of_not_ge dl),weightedPrefix]
    apply (sum_le_sum loc).trans
    rw [← sum_filter,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (subsetCoprimeSum T N pr F (fun n hn => div_nonneg
      (polyPos _ (sub_nonneg.mpr (subBound _ (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2))) (Nat.cast_nonneg _))).trans
      (oneHarmonicStep k N y yp bound)

#print axioms primePowerPrefix
end
end LegendreP2.Proofs.H28
