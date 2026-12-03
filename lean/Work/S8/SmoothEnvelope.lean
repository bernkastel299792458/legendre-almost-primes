import S8.SmoothMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Set MeasureTheory intervalIntegral Q6
open Finset (sum_le_sum)
open private smoothRate_le from LegendreP2.Proofs.Q6.SmoothTreeGrid
noncomputable section

/-- Integral test with an allowed integrable singularity at the origin. -/
theorem positive_frequencies (g : ℝ → ℝ) (down : AntitoneOn g (Ioi 0))
    (pos : ∀ x ∈ Ioi 0, 0 ≤ g x) (ig : IntegrableOn g (Ioi 0))
    (f : ℕ → ℝ) (f0 : ∀ n, 0 ≤ f n)
    (bound : ∀ n : ℕ, f n ≤ g ((n+1:ℕ):ℝ)) :
    ∑' n, f n ≤ ∫ x in Ioi 0, g x := by
  apply Real.tsum_le_of_sum_range_le f0
  intro N
  apply (sum_le_sum fun n _ => bound n).trans
  have hi : IntegrableOn g (Icc 0 (N:ℝ)) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (μ:=volume)).mpr (ig.mono_set Ioc_subset_Ioi_self)
  have h := AntitoneOn.sum_le_integral_of_integrableOn (x₀ := (0:ℝ)) (a := N)
    (down.mono Ioc_subset_Ioi_self) (by simpa using hi)
  simp only [zero_add] at h
  apply h.trans
  rw [integral_of_le (Nat.cast_nonneg _)]
  exact setIntegral_mono_set ig (ae_restrict_of_forall_mem measurableSet_Ioi pos)
    Ioc_subset_Ioi_self.eventuallySubset

/-- Integrate two decreasing power majorants down to their real crossing point.
The frequency cutoff may be less than one or larger than any enumerated grid. -/
theorem two_power (A B R p q : ℝ) (a0 : 0≤A) (b0 : 0≤B) (r0 : 0<R)
    (p1 : -1<p) (p0 : p≤0) (q1 : q < -1)
    (f : ℕ → ℝ) (f0 : ∀ n, 0≤f n)
    (lo : ∀ n : ℕ, f n ≤ A*((n+1:ℕ):ℝ)^p)
    (hi : ∀ n : ℕ, f n ≤ B*((n+1:ℕ):ℝ)^q) :
    ∑' n, f n ≤ A*(R^(p+1)/(p+1)) + B*(-R^(q+1)/(q+1)) := by
  let g (x : ℝ) := min (A*x^p) (B*x^q)
  have gp : ∀ x∈Ioi (0:ℝ), 0≤g x := fun x hx => le_min
    (mul_nonneg a0 (Real.rpow_nonneg (le_of_lt hx) _)) (mul_nonneg b0 (Real.rpow_nonneg (le_of_lt hx) _))
  have anti : AntitoneOn g (Ioi 0) := fun x hx y _ xy => min_le_min
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx xy p0) a0)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx xy (by linarith)) b0)
  have gm : Measurable g := by dsimp [g]; fun_prop
  have il : IntegrableOn (fun x : ℝ => A*x^p) (Ioc 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le r0.le).mp
      (intervalIntegrable_rpow' p1)).const_mul A
  have ir : IntegrableOn (fun x : ℝ => B*x^q) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt q1 r0).const_mul B
  have ael : ∀ᵐ x ∂volume.restrict (Ioc 0 R), ‖g x‖ ≤ A*x^p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (gp x hx.1)]
    exact min_le_left _ _
  have aer : ∀ᵐ x ∂volume.restrict (Ioi R), ‖g x‖ ≤ B*x^q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (gp x (r0.trans hx))]
    exact min_le_right _ _
  have gil : IntegrableOn g (Ioc 0 R) := il.mono' gm.aestronglyMeasurable ael
  have gir : IntegrableOn g (Ioi R) := ir.mono' gm.aestronglyMeasurable aer
  have gi : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi r0.le]
    exact integrableOn_union.mpr ⟨gil,gir⟩
  apply (positive_frequencies g anti gp gi f f0 (fun n => le_min (lo n) (hi n))).trans
  rw [← Ioc_union_Ioi_eq_Ioi r0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi gil gir]
  apply (add_le_add (integral_mono_ae gil il (ae_of_all _ fun x => min_le_left _ _))
    (integral_mono_ae gir ir (ae_of_all _ fun x => min_le_right _ _))).trans_eq
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← integral_of_le r0.le, integral_rpow (Or.inl p1),
    Real.zero_rpow (by linarith), sub_zero, integral_Ioi_rpow_of_lt q1 r0]

/-- An exact absolute moment, uniform in the physical width T. -/
theorem cusp_moment (T a : ℝ) (t0 : 0<T) (a0 : 0<a) (a1 : a<1)
    (f : ℕ → ℝ) (f0 : ∀ n, 0≤f n)
    (lo : ∀ n : ℕ, f n ≤ ((n+1:ℕ):ℝ)^(a-1))
    (hi : ∀ n : ℕ, f n ≤ T*((n+1:ℕ):ℝ)^(a-2)) :
    ∑' n, f n ≤ T^a / (a*(1-a)) := by
  apply (two_power 1 T T (a-1) (a-2) zero_le_one t0.le t0
    (by linarith) (by linarith) (by linarith) f f0 (by simpa using lo) hi).trans_eq
  rw [show a-1+1=a by ring,show a-2+1=a-1 by ring, Real.rpow_sub_one t0.ne']
  have na : a-1≠0 := by linarith
  have pa : 1-a≠0 := by linarith
  field_simp [na,pa,t0.ne',a0.ne']
  <;> ring

/-- Smooth fourth-root (and other positive) moments keep the individual box size. -/
theorem smooth_cusp (U V l s a : ℝ) (u0 : 0<U) (v0 : 0<V) (l0 : 0≤l) (s0 : 0<s)
    (a0 : 0<a) (a1 : a<1) :
    ∑' n : ℕ, ((n+1:ℕ):ℝ)^a * smoothRate (U/2) (V/2) U V (n+1) l s ≤
      (U*V/(π*s))^a / (a*(1-a)) / π := by
  let T := U*V/(π*s)
  let w (n : ℕ) := smoothRate (U/2) (V/2) U V (n+1) l s
  let f (n : ℕ) := ((n+1:ℕ):ℝ)^a * w n
  have t0 : 0<T := by dsimp [T]; positivity
  have pos : ∀ n : ℕ, 0≤f n := fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (smoothRate_nonneg _ _ _ _ _ _ _ (by positivity) (by positivity) l0 s0.le)
  have head (n : ℕ) : π*f n ≤ ((n+1:ℕ):ℝ)^(a-1) := by
    let k : ℕ := n+1
    have kp : 0<(k:ℝ) := by dsimp [k]; positivity
    have cap : w n ≤ 1/(π*k) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    change π*((k:ℝ)^a*w n) ≤ (k:ℝ)^(a-1)
    rw [← mul_assoc,Real.rpow_sub_one kp.ne']
    apply (mul_le_mul_of_nonneg_left cap (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg kp.le _))).trans_eq
    field_simp
  have tail_bound (n : ℕ) : π*f n ≤ T*((n+1:ℕ):ℝ)^(a-2) := by
    let k : ℕ := n+1
    have kp : 0<(k:ℝ) := by dsimp [k]; positivity
    have cap := smoothRate_le U V k l s u0 v0 (by dsimp [k];omega) s0
    change π*((k:ℝ)^a*w n) ≤ T*(k:ℝ)^(a-2)
    rw [← mul_assoc,Real.rpow_sub kp,Real.rpow_two]
    apply (mul_le_mul_of_nonneg_left cap (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg kp.le _))).trans_eq
    dsimp [T]
    field_simp
    <;> ring
  have all := cusp_moment T a t0 a0 a1 (fun n => π*f n) (fun n => mul_nonneg Real.pi_pos.le (pos n)) head tail_bound
  rw [tsum_mul_left] at all
  exact (le_div_iff₀ Real.pi_pos).mpr ((mul_comm _ _).le.trans all)

#print axioms positive_frequencies
#print axioms two_power
#print axioms cusp_moment
#print axioms smooth_cusp
end
end LegendreP2.Proofs.S8SmoothMoments
