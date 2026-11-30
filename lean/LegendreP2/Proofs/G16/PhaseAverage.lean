import LegendreP2.Proofs.G16.F2b

/-! S8 PHASE8 §2, translated averages. Integrate the entire signed divisor sum
before taking its absolute value. The two bounds use the oscillation of the
combined sawtooth and the oscillation of its primitive, respectively. -/

noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G16

private abbrev wave (t : ℝ) : ℝ := Int.fract t - 1/2
private def translated (M : ℕ) (a : ℕ → ℝ) (q X s : ℝ) : ℝ :=
  ∑ d ∈ M.divisors, a d * wave ((X+s)/(q*d))

private lemma wave_int (X c T : ℝ) :
    IntervalIntegrable (fun s : ℝ => wave ((X+s)/c)) volume 0 T :=
  saw_comp_intervalIntegrable (fun s : ℝ => (X+s)/c) (by fun_prop) 0 T

private lemma translated_int (M : ℕ) (a : ℕ → ℝ) (q X T : ℝ) :
    IntervalIntegrable (translated M a q X) volume 0 T := by
  apply intervalIntegrable_iff.mpr
  exact integrable_finsetSum M.divisors fun d _ => ((wave_int X (q*d) T).const_mul (a d)).def'

private lemma translated_primitive
    (hsaw : ∀ u v : ℝ, (∫ t in u..v, wave t) =
      ((Int.fract v)^2 - Int.fract v)/2 - ((Int.fract u)^2 - Int.fract u)/2)
    (M : ℕ) (a : ℕ → ℝ) (q X T : ℝ) (hq : 0 < q) :
    (∫ s in (0:ℝ)..T, translated M a q X s) =
      q * (phasePrimitive M a ((X+T)/q) - phasePrimitive M a (X/q)) := by
  unfold translated phasePrimitive
  rw [intervalIntegral.integral_finsetSum (s := M.divisors)
    (fun d _ => (wave_int X (q*d) T).const_mul (a d)), ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hc : q * (d : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun t : ℝ => wave (t/(q*d))) X,
    intervalIntegral.integral_comp_div wave hc, hsaw]
  simp only [add_zero, smul_eq_mul, div_div]
  ring

private lemma hard_sum (M : ℕ) (a : ℕ → ℝ) (q x h : ℝ) :
    (∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 0) =
      translated M a q x 0 - translated M a q (x+h) 0 := by
  simp [latticeError, translated, wave, mul_sub, Finset.sum_sub_distrib]

private lemma smooth_sum (M : ℕ) (a : ℕ → ℝ) (q x h δ : ℝ) (hδ : δ ≠ 0) :
    (∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 δ) =
      (∫ s in (0:ℝ)..δ*h, translated M a q x s - translated M a q (x+(1-δ)*h) s) / (δ*h) := by
  let Y := x+(1-δ)*h
  let T := δ*h
  have hshuffle (s : ℝ) : x+s+(1-δ)*h = Y+s := by dsimp [Y]; ring
  simp only [latticeError, ite_eq_right hδ, add_zero, hshuffle, mul_div_assoc', ← Finset.sum_div]
  congr 1
  unfold translated
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [intervalIntegral.integral_finsetSum (s := M.divisors) (fun d _ =>
    ((wave_int x (q*d) T).sub (wave_int Y (q*d) T)).const_mul (a d))]
  simp only [intervalIntegral.integral_const_mul, wave, Y, T]

/-- The hard and smoothed estimates from global oscillations. -/
theorem phase_block_of_osc
    (hsaw : ∀ u v : ℝ, (∫ t in u..v, wave t) =
      ((Int.fract v)^2 - Int.fract v)/2 - ((Int.fract u)^2 - Int.fract u)/2)
    (M : ℕ) (a : ℕ → ℝ) (K₀ K₁ x h q δ : ℝ)
    (_hM : 0 < M) (hq : 0 < q) (hh : 0 < h) (hd : 0 ≤ δ ∧ δ ≤ 1/2)
    (hE : ∀ u v : ℝ, |(∑ d ∈ M.divisors, a d * (Int.fract (u/d) - 1/2)) -
        (∑ d ∈ M.divisors, a d * (Int.fract (v/d) - 1/2))| ≤ K₀)
    (hP : ∀ u v : ℝ, |phasePrimitive M a u - phasePrimitive M a v| ≤ K₁) :
    |∑ d ∈ M.divisors, a d * latticeError x h (q*d) 0 δ| ≤
      if δ = 0 then K₀ else min K₀ (2*K₁*q/(δ*h)) := by
  have bound (X Y s : ℝ) : |translated M a q X s - translated M a q Y s| ≤ K₀ := by
    simpa only [translated, wave, div_div] using hE ((X+s)/q) ((Y+s)/q)
  by_cases hδ : δ = 0
  · subst δ
    rw [ite_eq_left rfl, hard_sum]
    exact bound x (x+h) 0
  rw [ite_eq_right hδ, smooth_sum M a q x h δ hδ]
  let Y := x+(1-δ)*h
  let T := δ*h
  have hT : 0 < T := mul_pos (lt_of_le_of_ne hd.1 (Ne.symm hδ)) hh
  rw [abs_div, abs_of_pos hT]
  apply le_min
  · apply (div_le_iff₀ hT).mpr
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun s => translated M a q x s - translated M a q Y s)
        (fun s _ => (Real.norm_eq_abs _).symm ▸ bound x Y s))
  · apply (div_le_div_iff_of_pos_right hT).mpr
    rw [intervalIntegral.integral_sub (translated_int M a q x T) (translated_int M a q Y T),
      translated_primitive hsaw M a q x T hq, translated_primitive hsaw M a q Y T hq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hq]
    linarith [mul_le_mul_of_nonneg_left (hP ((x+T)/q) (x/q)) hq.le,
      mul_le_mul_of_nonneg_left (hP ((Y+T)/q) (Y/q)) hq.le]

end LegendreP2.Proofs.G16
