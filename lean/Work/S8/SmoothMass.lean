import S8.SmoothEnvelope

namespace LegendreP2.Proofs.S8SmoothMoments
open Real Set MeasureTheory intervalIntegral Q6
open private smoothRate_le from LegendreP2.Proofs.Q6.SmoothTreeGrid
noncomputable section

/-- The total mass of a flat head, harmonic middle, and quadratic tail.
Both turning points are real, so the inequality also covers boxes below the first frequency. -/
theorem flat_harmonic_tail (R S : ℝ) (r0 : 0<R) (rs : R≤S)
    (f : ℕ → ℝ) (f0 : ∀ n, 0≤f n)
    (left : ∀ n, f n ≤ 1/R)
    (middle : ∀ n : ℕ, f n ≤ 1/((n+1:ℕ):ℝ))
    (right : ∀ n : ℕ, f n ≤ S/((n+1:ℕ):ℝ)^2) :
    ∑' n, f n ≤ 2+Real.log (S/R) := by
  have s0 := r0.trans_le rs
  let g (x : ℝ) := min (1/R) (min (1/x) (S/x^2))
  have gp : ∀ x∈Ioi (0:ℝ), 0≤g x := fun x hx => le_min (by positivity)
    (le_min (one_div_nonneg.mpr (le_of_lt hx)) (div_nonneg s0.le (sq_nonneg _)))
  have anti : AntitoneOn g (Ioi 0) := fun x hx y _ xy => min_le_min le_rfl (min_le_min
    (one_div_le_one_div_of_le hx xy)
    (div_le_div_of_nonneg_left s0.le (sq_pos_of_pos hx) (pow_le_pow_left₀ (le_of_lt hx) xy 2)))
  have gm : Measurable g := by dsimp [g]; fun_prop
  have A : IntegrableOn (fun _ : ℝ => 1/R) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le r0.le).mp intervalIntegrable_const
  have B : IntegrableOn (fun x : ℝ => 1/x) (Ioc R S) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le rs).mp
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le rs]
    exact continuousOn_const.div continuousOn_id fun x hx => (r0.trans_le hx.1).ne'
  have power (x : ℝ) (xp : 0≤x) : S/x^2 = S*x^(-2:ℝ) := by
    rw [Real.rpow_neg xp,Real.rpow_two,div_eq_mul_inv]
  have C' : IntegrableOn (fun x : ℝ => S*x^(-2:ℝ)) (Ioi S) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) s0).const_mul S
  have C : IntegrableOn (fun x : ℝ => S/x^2) (Ioi S) := C'.congr_fun
    (fun x hx => (power x (s0.trans hx).le).symm) measurableSet_Ioi
  have cap {t : Set ℝ} {h : ℝ → ℝ} (mt : MeasurableSet t) (sub : t ⊆ Ioi 0)
      (ih : IntegrableOn h t) (bound : ∀ x, g x ≤ h x) : IntegrableOn g t := by
    apply ih.mono' gm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem mt] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (gp x (sub hx))]
    exact bound x
  have first := cap measurableSet_Ioc Ioc_subset_Ioi_self A (fun _ => min_le_left _ _)
  have mid := cap measurableSet_Ioc (fun x hx => r0.trans hx.1) B
    (fun _ => (min_le_right _ _).trans (min_le_left _ _))
  have last := cap measurableSet_Ioi (fun x hx => s0.trans hx) C
    (fun _ => (min_le_right _ _).trans (min_le_right _ _))
  have pieces : Ioc 0 R ∪ (Ioc R S ∪ Ioi S) = Ioi 0 := by
    rw [Ioc_union_Ioi_eq_Ioi rs,Ioc_union_Ioi_eq_Ioi r0.le]
  have ig : IntegrableOn g (Ioi 0) := by
    rw [←pieces,integrableOn_union,integrableOn_union]
    exact ⟨first,mid,last⟩
  apply (positive_frequencies g anti gp ig f f0 (fun n => le_min (left n) (le_min (middle n) (right n)))).trans
  rw [←Ioc_union_Ioi_eq_Ioi r0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi first
    (ig.mono_set (Ioi_subset_Ioi r0.le)), ←Ioc_union_Ioi_eq_Ioi rs,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi mid last]
  have h₁ := integral_mono_ae first A (ae_of_all _ fun _ => min_le_left _ _)
  have h₂ := integral_mono_ae mid B (ae_of_all _ fun _ => (min_le_right _ _).trans (min_le_left _ _))
  have h₃ := integral_mono_ae last C' (ae_restrict_of_forall_mem measurableSet_Ioi
    fun x hx => ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (power x (s0.trans hx).le))
  apply (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq
  rw [←integral_of_le r0.le, ←integral_of_le rs, intervalIntegral.integral_const,integral_one_div_of_pos r0 s0,
    MeasureTheory.integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) s0]
  norm_num [Real.rpow_neg s0.le,smul_eq_mul]
  field_simp
  <;> ring

/-- Total frequency mass of the physical trapezoidal window with no spatial-size loss. -/
theorem smooth_mass (U V l s : ℝ) (u0 : 0<U) (v0 : 0<V) (l0 : 0<l) (s0 : 0<s) (order : s≤4*l) :
    ∑' n : ℕ, smoothRate (U/2) (V/2) U V (n+1) l s ≤ (2+Real.log (4*l/s))/π := by
  let R := U*V/(4*π*l)
  let S := U*V/(π*s)
  let f (n : ℕ) := smoothRate (U/2) (V/2) U V (n+1) l s
  have r : 0<R := by dsimp [R]; positivity
  have o : R≤S := by
    unfold R S
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left order Real.pi_pos.le]
  have left (n : ℕ) : π*f n ≤ 1/R := by
    let k : ℕ := n+1
    have kp : 0<(k:ℝ) := by dsimp [k]; positivity
    have h : f n ≤ (π*k*l/((U/2)*(V/2)))/(π*k) :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    apply (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans_eq
    dsimp only [R]
    field_simp
    <;> ring
  have mid (n : ℕ) : π*f n ≤ 1/((n+1:ℕ):ℝ) := by
    have h : f n ≤ 1/(π*((n+1:ℕ):ℝ)) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    apply (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans_eq
    field_simp
  have last (n : ℕ) : π*f n ≤ S/((n+1:ℕ):ℝ)^2 := by
    have h := smoothRate_le U V (n+1) l s u0 v0 (by omega) s0
    apply (mul_le_mul_of_nonneg_left h Real.pi_pos.le).trans_eq
    dsimp only [S]
    field_simp
  have all := flat_harmonic_tail R S r o (fun n=>π*f n)
    (fun n => mul_nonneg Real.pi_pos.le
      (smoothRate_nonneg _ _ _ _ _ _ _ (by positivity) (by positivity) l0.le s0.le)) left mid last
  have id : S/R=4*l/s := by dsimp only [S,R]; field_simp
  rw [tsum_mul_left,id] at all
  exact (le_div_iff₀ Real.pi_pos).mpr ((mul_comm _ _).le.trans all)

#print axioms flat_harmonic_tail
#print axioms smooth_mass
end
end LegendreP2.Proofs.S8SmoothMoments
