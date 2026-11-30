import LegendreP2.Skeleton.SieveSquare

/-! # The smoothed lattice discrepancy (F2b)

S8, `SMOOTH_PROOF.md`, section 格点误差与标签下筛. Integrating the centered
sawtooth over a full period gives zero. Its periodic primitive ranges from
−1/8 to 0, so each endpoint of the moving interval contributes at most d/8.
-/

noncomputable section
open MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G16

/-- The centered fractional part stays bounded after any measurable change of variable. -/
theorem saw_comp_intervalIntegrable (f : ℝ → ℝ) (hf : Measurable f) (u v : ℝ) :
    IntervalIntegrable (fun t => Int.fract (f t) - 1/2) volume u v := by
  apply (intervalIntegrable_const (c := (1/2 : ℝ))).mono_fun'
  · exact (hf.fract.sub measurable_const).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    change ‖Int.fract (f t) - 1/2‖ ≤ 1/2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg (f t), Int.fract_lt_one (f t)]

theorem saw_intervalIntegrable (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => Int.fract t - 1/2) volume u v :=
  saw_comp_intervalIntegrable id measurable_id u v

private theorem saw_integral_unit {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (∫ t in (0:ℝ)..y, Int.fract t - 1/2) = (y^2 - y)/2 := by
  calc
    _ = ∫ t in (0:ℝ)..y, t - 1/2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hy
      intro t ht
      dsimp
      rw [Int.fract_eq_self.mpr ⟨ht.1.le, ht.2.trans_le hy'⟩]
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => (1/2 : ℝ))
        (continuous_id.intervalIntegrable ..)
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

private theorem saw_integral_from_zero (y : ℝ) :
    (∫ t in (0:ℝ)..y, Int.fract t - 1/2) = ((Int.fract y)^2 - Int.fract y)/2 := by
  have hp : Function.Periodic (fun t : ℝ => Int.fract t - 1/2) 1 :=
    fun t => congrArg (fun z : ℝ => z - 1/2) (Int.fract_periodic ℝ t)
  have period := hp.intervalIntegral_add_zsmul_eq ⌊y⌋ (Int.fract y) saw_intervalIntegrable
  rw [hp.intervalIntegral_add_eq (Int.fract y) 0] at period
  simp only [zero_add, zsmul_eq_mul, mul_one, Int.fract_add_floor] at period
  rw [saw_integral_unit (by norm_num) (by norm_num : (1:ℝ) ≤ 1)] at period
  norm_num at period
  rw [← intervalIntegral.integral_add_adjacent_intervals (saw_intervalIntegrable 0 (Int.fract y))
    (saw_intervalIntegrable (Int.fract y) y), period, add_zero]
  exact saw_integral_unit (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- Endpoint formula, valid even if the interval crosses integer jumps. -/
theorem saw_integral (u v : ℝ) :
    (∫ t in u..v, Int.fract t - 1/2) =
      ((Int.fract v)^2 - Int.fract v)/2 - ((Int.fract u)^2 - Int.fract u)/2 := by
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (saw_intervalIntegrable 0 u) (saw_intervalIntegrable u v)
  rw [saw_integral_from_zero u, saw_integral_from_zero v] at hs
  linarith

private theorem saw_primitive_range (t : ℝ) :
    -(1/8 : ℝ) ≤ ((Int.fract t)^2 - Int.fract t)/2 ∧
      ((Int.fract t)^2 - Int.fract t)/2 ≤ 0 := by
  constructor
  · nlinarith [sq_nonneg (Int.fract t - 1/2)]
  · nlinarith [mul_nonneg (Int.fract_nonneg t) (sub_nonneg.mpr (Int.fract_lt_one t).le)]

private theorem saw_scaled_integral_bound (B d c : ℝ) (hd : 0 < d) :
    |∫ t in (0:ℝ)..B, Int.fract (t/d+c) - 1/2| ≤ d/8 := by
  rw [intervalIntegral.integral_comp_div_add (fun t : ℝ => Int.fract t - 1/2) hd.ne' c,
    saw_integral, smul_eq_mul, abs_mul, abs_of_pos hd]
  apply le_trans (mul_le_mul_of_nonneg_left _ hd.le) (le_of_eq (show d*(1/8) = d/8 by ring))
  rw [abs_le]
  have h₁ := saw_primitive_range (B/d+c)
  have h₂ := saw_primitive_range (0/d+c)
  constructor <;> linarith

theorem lattice_smooth (x h d θ δ : ℝ) (hh : 0 < h) (hd : 0 < d)
    (hδ : 0 < δ ∧ δ ≤ 1/2) :
    |latticeError x h d θ δ| ≤ min 1 (d/(4*δ*h)) := by
  let B := δ*h
  let A := (1-δ)*h
  let f := fun c t : ℝ => Int.fract (t/d+c) - 1/2
  let c₁ := x/d+θ
  let c₂ := (x+A)/d+θ
  have hB : 0 < B := mul_pos hδ.1 hh
  have he : latticeError x h d θ δ = (∫ t in (0:ℝ)..B, f c₁ t - f c₂ t) / B := by
    unfold latticeError
    rw [ite_eq_right hδ.1.ne']
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f, c₁, c₂, A]
    rw [show (x+t)/d+θ = t/d+(x/d+θ) by ring,
      show (x+t+(1-δ)*h)/d+θ = t/d+((x+(1-δ)*h)/d+θ) by ring]
  rw [he, abs_div, abs_of_pos hB]
  apply le_min
  · apply (div_le_iff₀ hB).mpr
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := B)
      (C := 1) (f := fun t => f c₁ t - f c₂ t) (by
        intro t _
        rw [Real.norm_eq_abs, abs_le]
        dsimp [f]
        constructor <;> linarith [Int.fract_nonneg (t/d+c₁), Int.fract_lt_one (t/d+c₁),
          Int.fract_nonneg (t/d+c₂), Int.fract_lt_one (t/d+c₂)])
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hB] using hb
  · have hi (c : ℝ) : IntervalIntegrable (f c) volume 0 B :=
      saw_comp_intervalIntegrable (fun t => t/d+c) (by fun_prop) 0 B
    rw [intervalIntegral.integral_sub (hi c₁) (hi c₂)]
    have hb := (abs_sub _ _).trans (add_le_add (saw_scaled_integral_bound B d c₁ hd)
      (saw_scaled_integral_bound B d c₂ hd))
    calc
      _ ≤ (d/8+d/8)/B := (div_le_div_iff_of_pos_right hB).mpr hb
      _ = _ := by dsimp [B]; ring

end LegendreP2.Proofs.G16

