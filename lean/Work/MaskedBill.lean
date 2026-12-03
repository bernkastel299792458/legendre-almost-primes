import EarlyMaskedEnergy
import Block16Paid

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def multiplier (z j : ℕ) := if j<9 then min 1 (Real.sqrt (NineMasks.maskRate z j)/34) else 1
def primeMass (n : ℕ) := ∑ q∈primes n, (squareWeight row n 1 q)^2/q

theorem gram_above_34 : (34:ℝ) < AllEndpoints.gramFloor 0 := by
  let t : ℚ := row.tau*226*rad
  have field : (row.tau:ℝ)*226*(rad:ℝ)=(t:ℝ) := by dsimp [t]; push_cast; rfl
  change 34 < (row.tau:ℝ)*226*(rad:ℝ) + fixedGramIntercept ((row.tau:ℝ)*226*(rad:ℝ))
  rw [field]
  apply lt_of_lt_of_le _ (add_le_add_right (le_max_right 0 _) _)
  change 34 < (t:ℝ) + (1.332-12*Real.exp (-(t:ℝ)/3))
  rw [show (1.332:ℝ) = 1332/1000 by norm_num]
  have val : t = 3346574833333333333333339139/12031136000000000000000020800 * (13/25)*226 := by decide +kernel
  rw [val]; push_cast; interval_cert 36 24

theorem multiplier_nonneg (z j : ℕ) : 0  ≤  multiplier z j := by
  unfold multiplier; split <;> positivity

private theorem min_energy {m top rate G : ℝ} (m0 : 0 ≤ m) (Gpos : 34 ≤ G) (rp : 0 ≤ rate) (base : m ≤ top)
    (masked : G^2*m ≤ rate*top) : m  ≤  (min 1 (Real.sqrt rate/34))^2*top := by
  rcases le_total 1 (Real.sqrt rate/34) with h|h
  · simpa [min_eq_left h] using base
  · rw [min_eq_right h, div_pow, Real.sq_sqrt rp]
    have hsmall : (34:ℝ)^2*m ≤ G^2*m := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) Gpos 2) m0
    nlinarith only [hsmall.trans masked]

private theorem rate_nonneg (z j : ℕ) (hj : j<9) : 0  ≤  NineMasks.maskRate z j := by
  have cap := (by decide +kernel : ∀ d ∈ (210:ℕ).divisors, ∀ i∈range 9, 0 ≤ Early.capNum d i)
    (z.gcd 210) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩) j (mem_range.mpr hj)
  have rc : 0 ≤ ((Early.capNum (z.gcd 210) j/axisScale:ℚ):ℝ) := by exact_mod_cast div_nonneg cap (by norm_num : (0:ℚ) ≤ axisScale)
  unfold NineMasks.maskRate; positivity

theorem nine_right (n g e i j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    (∑ v∈(box n g e i j hg he).right, (rightWeight n g e v)^2)  ≤  multiplier (g*e) j ^2*V n g e j := by
  have base := AllEndpoints.actual_right_energy n g e i j 0 onRow hg he
  change (∑ v∈(box n g e i j hg he).right, (rightWeight n g e v)^2)  ≤  V n g e j at base
  by_cases hj : j<9
  · rw [multiplier,if_pos hj]
    exact min_energy (by positivity) gram_above_34.le (rate_nonneg (g*e) j hj) base
      (NineMasks.masked_right_energy n g e i j 0 onRow hg he hj)
  · simpa only [multiplier,if_neg hj,one_pow,one_mul] using base

theorem nine_left (n g e i j : ℕ) (onRow : row.Contains (logX n)) (hg : 0<g) (he : 0<e) :
    (∑ m∈(box n g e i j hg he).left, (leftWeight n g e m)^2)  ≤ 
      (Real.sqrt (primeMass n)*multiplier (g*e) i)^2 * U n g e i := by
  have p0 : 0 ≤ primeMass n := by unfold primeMass; positivity
  rw [show (Real.sqrt (primeMass n)*multiplier (g*e) i)^2*U n g e i = multiplier (g*e) i ^2 * (U n g e i*primeMass n) by rw [mul_pow,Real.sq_sqrt p0];ring]
  have base := AllEndpoints.actual_left_energy n g e i j 0 onRow hg he
  change (∑ m∈(box n g e i j hg he).left, (leftWeight n g e m)^2)  ≤  U n g e i * primeMass n at base
  by_cases hi : i<9
  · rw [multiplier,if_pos hi]
    apply min_energy (by positivity) gram_above_34.le (rate_nonneg (g*e) i hi) base
    have h := NineMasks.masked_left_energy n g e i j 0 onRow hg he hi
    change (AllEndpoints.gramFloor 0)^2*(∑ m∈(box n g e i j hg he).left,(leftWeight n g e m)^2) ≤ NineMasks.maskRate (g*e) i * U n g e i * primeMass n at h
    exact h.trans_eq (mul_assoc ..)
  · simpa only [multiplier,if_neg hi,one_pow,one_mul] using base

def nineFee (n g e i j : ℕ) := bill (U n g e i) (V n g e j) (X n g e) (H n g e)
    (Real.sqrt (primeMass n)*multiplier (g*e) i) (multiplier (g*e) j) g i j

theorem masked_box_paid (n g e i j : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n))
    (hg : 0<g) (he : 0<e) (hi : i∈leftLevels n g e) (hj : j∈rightLevels n g e) :
    |localError n g e i j hg he|  ≤  nineFee n g e i j :=
  actual_moment_bill n g e i j hn onRow hg he hi hj _ _ (mul_nonneg (Real.sqrt_nonneg _) (multiplier_nonneg _ _))
    (multiplier_nonneg _ _) (nine_left n g e i j onRow hg he) (nine_right n g e i j onRow hg he)

theorem masked_total (n : ℕ) (hn : 1 ≤ n) (onRow : row.Contains (logX n)) :
    |∑ q ∈ primes n, job.model.remainderAt row n q|  ≤  ∑ g ∈ Icc 1 (M n), ∑ e ∈ Icc 1 (M n),
    |(ArithmeticFunction.moebius e:ℝ)| *(∑ i∈leftLevels n g e, ∑ j∈rightLevels n g e, nineFee n g e i j) := by
  rw [actual_grid]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g hg
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  have gp : 0<g := (mem_Icc.mp hg).1
  have ep : 0<e := (mem_Icc.mp he).1
  simp only [abs_mul,dite_eq_left gp,dite_eq_left ep]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j hj => masked_box_paid n g e i j hn onRow gp ep hi hj)

#print axioms masked_total
end
end ClosedCusp.Block16
