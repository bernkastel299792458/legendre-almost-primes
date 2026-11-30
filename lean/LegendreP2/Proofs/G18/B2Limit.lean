import LegendreP2.Proofs.G18.B2Finite
import LegendreP2.Proofs.G18.PoissonApprox
import LegendreP2.Proofs.G18.PoissonCosts

/-! S2/PRIME.md P1, B2. Subtract the Vaaler-weighted interior modes before
taking the limit. Only a fixed finite set of those modes survives. -/

namespace LegendreP2.Proofs.G18
open LegendreP2 LegendreP2.Skeleton MeasureTheory Set Filter Finset
open scoped Topology
noncomputable section

theorem poissonTail_generic {a b A B : ℝ} {f d : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) (hd : ContinuousOn d (uIcc a b))
    (hA : |A| ≤ 1/2) (hAB : A ≤ B)
    (hmode : ∀ j : ℕ, let m := (j:ℝ)+1
      Real.pi * ‖(poissonMode a b f d m - poissonMode a b f d (-m))/(m:ℂ) -
        (if m < B+1/2 then ∫ x in a..b, fourierE (f x-m*x) else 0)‖ ≤
        poissonEndpointCost A m + poissonEndpointCost B m +
        (if m < B+1/2 then 1/m else poissonEndpointCost (-A) m + poissonEndpointCost (-B) m)) :
    ‖(∫ x in a..b, (saw x : ℂ) * poissonWaveDeriv f d x) -
      ∑ j ∈ range ⌈B+1/2⌉₊, (if (j+1:ℝ)<B+1/2 then
        ∫ x in a..b, fourierE (f x-(j+1:ℝ)*x) else 0)‖ ≤
      3 + 3/Real.pi * Real.log (B-A+2) := by
  let M := ⌈B+1/2⌉₊
  let r (j : ℕ) := (j:ℝ)+1
  let w (n j : ℕ) := Vaaler.weight (r j/(n+1:ℝ))
  let p (j : ℕ) := (poissonMode a b f d (r j) - poissonMode a b f d (-r j))/(r j:ℂ)
  let q (j : ℕ) : ℂ := if r j < B+1/2 then ∫ x in a..b, fourierE (f x-r j*x) else 0
  let price (j : ℕ) := poissonEndpointCost A (r j) + poissonEndpointCost B (r j) +
    (if r j < B+1/2 then 1/r j else poissonEndpointCost (-A) (r j) + poissonEndpointCost (-B) (r j))
  let g := poissonWaveDeriv f d
  have hg : ContinuousOn g (uIcc a b) := by
    have he : Continuous fourierE := by unfold fourierE; fun_prop
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hd)).mul
      (he.comp_continuousOn hf)
  have hq : Tendsto (fun n : ℕ => ∑ j ∈ range M, (w n j : ℂ)*q j)
      atTop (𝓝 (∑ j ∈ range M, q j)) := by
    apply tendsto_finsetSum
    intro j _
    have hw := poissonWeight_tendsto (r j) (by dsimp [r]; positivity)
    simpa only [w, Function.comp_apply, Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).mul_const (q j))
  have hfint := (poissonPoly_integral_tendsto hg).sub hq
  have he (n : ℕ) : (∫ x in a..b, Vaaler.poly n x*g x) =
      ∑ j ∈ range n, (w n j : ℂ)*p j := by
    rw [show g = poissonWaveDeriv f d by rfl, poissonPoly_integral_eq n hf hd]
    apply sum_congr rfl
    intro j _
    dsimp only [w,r,p]
    ring
  have hfin (n : ℕ) (hn : M ≤ n) :
      (∑ j ∈ range M, (w n j : ℂ)*q j) = ∑ j ∈ range n, (w n j : ℂ)*q j := by
    apply sum_subset (range_mono hn)
    intro j _ hj
    have hM : B+1/2 ≤ (M:ℝ) := Nat.le_ceil _
    have hj' : (M:ℝ) ≤ j := by exact_mod_cast (not_lt.mp (fun h => hj (mem_range.mpr h)))
    dsimp only [q,r]
    rw [if_neg (show ¬ (j:ℝ)+1 < B+1/2 by linarith), mul_zero]
  refine le_trans (b := (3*Real.pi+3*Real.log (B-A+2))/Real.pi) ?_ ?_
  · apply le_of_tendsto hfint.norm
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [he n, hfin n hn, ← sum_sub_distrib]
    apply (le_div_iff₀ Real.pi_pos).mpr
    calc
      _ ≤ (∑ j ∈ range n, ‖(w n j : ℂ)*p j - (w n j : ℂ)*q j‖)*Real.pi :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) Real.pi_pos.le
      _ = ∑ j ∈ range n, Real.pi * ‖(w n j : ℂ)*(p j-q j)‖ := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_sub, mul_comm]
      _ ≤ ∑ j ∈ range n, price j := by
        apply sum_le_sum
        intro j hj
        have hnr : (j:ℝ) < n := by exact_mod_cast mem_range.mp hj
        have hw := Vaaler.weight_bounds (s := r j/(n+1:ℝ))
          (by dsimp [r]; positivity)
          ((div_lt_one (by positivity)).mpr (by dsimp [r]; linarith))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw.1]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _) hw.2) Real.pi_pos.le).trans (hmode j)
      _ ≤ _ := poissonPrice A B hA hAB n
  · apply le_of_eq
    field_simp

end
end LegendreP2.Proofs.G18
