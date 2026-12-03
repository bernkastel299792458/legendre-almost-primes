import LegendreP2.Proofs.H27a.RootBuckets

/-! S8 SMOOTH_PROOF. Upper-bound high prime masses on four subintervals
per half-logarithm bucket, charging a shared harmonic knot by its jump. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27 Finset

private def harmErr (a : ℚ) := endpointRate a / a^3
private def resid (a : ℚ) :=
  LegendreInputs.Hleft (Real.exp (a:ℝ)) - Real.log (a:ℝ) - LegendreInputs.mertensConstant

private theorem resid_bound (pe : LegendreInputs.PrimeEstimates) {a : ℚ} (ha : 7 ≤ a) :
    |resid a| ≤ (harmErr a:ℝ) := by
  have h := endpointRate_sound pe ha (Real.exp_pos (a:ℝ)) (Real.log_exp _).ge
  simpa only [LegendreInputs.center,Real.log_exp,resid,harmErr,sub_sub] using h

private def axisLogFee (a b : ℚ) : ℝ :=
  ∑ p ∈ axisPrimes (Real.exp (a:ℝ)) (Real.exp (b:ℝ)), Real.log p / p

private theorem segment (a b : ℚ) (ha : 0 < a) (hab : a ≤ b) :
    axisLogFee a b ≤ (b:ℝ)*(((tightLogBox (b/a)).hi:ℝ) + resid b-resid a) := by
  have ar : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have br : 0 < (b:ℝ) := Rat.cast_pos.mpr (ha.trans_le hab)
  have h := strict_mass (Real.exp_pos (a:ℝ)).le (Real.exp_le_exp.mpr (Rat.cast_le.mpr hab))
  have hr := (tightLogBox_sound (div_pos (ha.trans_le hab) ha)).2
  rw [Rat.cast_div,Real.log_div br.ne' ar.ne'] at hr
  unfold axisLogFee
  apply (sum_le_sum (g := fun p : ℕ => (b:ℝ)*(p:ℝ)⁻¹) (fun p hp => by
    have spec := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    have lp := (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr spec.2.pos)).mpr (Nat.lt_ceil.mp spec.1)
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right lp.le (by positivity))).trans
  rw [← mul_sum,← h]
  apply mul_le_mul_of_nonneg_left _ br.le
  dsimp only [resid]
  linarith only [hr]

def sumQuote (a prev : ℚ) : List ℚ → ℚ
  | [] => |prev| * harmErr a
  | b::bs => b*(tightLogBox (b/a)).hi + |prev-b| * harmErr a + sumQuote b b bs

def orderedEnds (a z : ℚ) : List ℚ → Prop
  | [] => a=z
  | b::bs => a ≤ b ∧ orderedEnds b z bs

private theorem ordered_le {a z : ℚ} (xs : List ℚ) (h : orderedEnds a z xs) : a ≤ z := by
  induction xs generalizing a with
  | nil => exact (show a=z from h).le
  | cons x xs ih => exact h.1.trans (ih h.2)

private theorem error (pe : LegendreInputs.PrimeEstimates) {a : ℚ} (ha : 7 ≤ a) (v : ℚ) : (v:ℝ)*resid a ≤ ((|v| * harmErr a:ℚ):ℝ) := by
  rw [Rat.cast_mul,Rat.cast_abs]
  calc
    (v:ℝ)*resid a ≤ |(v:ℝ)*resid a| := le_abs_self _
    _ = |(v:ℝ)| * |resid a| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (resid_bound pe ha) (abs_nonneg (v:ℝ))

private theorem quote_sound (pe : LegendreInputs.PrimeEstimates) {a z : ℚ} (prev : ℚ) (xs : List ℚ)
    (ha : 7 ≤ a) (h : orderedEnds a z xs) :
    axisLogFee a z + (prev:ℝ)*resid a ≤ (sumQuote a prev xs:ℝ) := by
  induction xs generalizing prev a with
  | nil =>
    obtain rfl := (show a=z from h)
    have hn : axisLogFee a a = 0 := by
      unfold axisLogFee axisPrimes
      apply sum_eq_zero
      intro p hp
      have le := (mem_filter.mp hp).2
      have lt := Nat.lt_ceil.mp (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).1
      exact False.elim (le.not_gt lt)
    rw [hn,zero_add]; exact error pe ha prev
  | cons b bs ih =>
    obtain ⟨hab,tail⟩ := h
    have split := axis_split (Real.exp (a:ℝ)) (Real.exp (b:ℝ)) (Real.exp (z:ℝ))
      (Real.exp_le_exp.mpr (Rat.cast_le.mpr hab)) (Real.exp_le_exp.mpr (Rat.cast_le.mpr (ordered_le bs tail)))
      (fun p => Real.log p / p)
    change axisLogFee a z = axisLogFee a b + axisLogFee b z at split
    have lower := ih b (ha.trans hab) tail
    have hj := error pe ha (prev-b)
    simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_abs] at hj
    rw [split,sumQuote]
    push_cast
    linarith only [segment a b (by linarith) hab, lower, hj]

def splitBucketPrice (j : ℕ) : ℚ :=
  let a := (j:ℚ)/2
  sumQuote a 0 [a+1/8,a+2/8,a+3/8,a+1/2]

theorem splitBucket (pe : LegendreInputs.PrimeEstimates) {j : ℕ} (hj : 22 ≤ j) :
    BucketBound j (splitBucketPrice j) := by
  intro z
  let a := (j:ℚ)/2
  let b := a+1/2
  have ha : 7 ≤ a := by
    dsimp [a]
    have : (22:ℚ) ≤ j := by exact_mod_cast hj
    linarith
  have sub : logBucket z j ⊆ axisPrimes (Real.exp (a:ℝ)) (Real.exp (b:ℝ)) := by
    intro p hp
    obtain ⟨hP,lo,hi⟩ := mem_filter.mp hp
    have pp := (mem_filter.mp hP).2.1
    have pp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp pp0).mp ?_),pp⟩,
      (Real.le_log_iff_exp_le pp0).mp ?_⟩
    · dsimp [b,a]; push_cast; linarith only [hi]
    · simpa [a] using lo
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => div_nonneg
      (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))) _
  have result := quote_sound pe (a:=a) (z:=b) 0 [a+1/8,a+2/8,a+3/8,a+1/2] ha (by
    norm_num [orderedEnds,b])
  simpa only [axisLogFee,splitBucketPrice,a,b,Rat.cast_zero,zero_mul,add_zero] using result

end LegendreP2.Proofs.H27a
