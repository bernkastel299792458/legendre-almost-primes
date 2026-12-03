import ProfileNine

namespace ClosedCusp.Block16
open ClosedCusp LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset
open scoped BigOperators
noncomputable section

def axisCost (d : ℕ) (s : ℝ) :=
  geAxisSeries (unitProfile d) 1 (dyadicRatio s) 9

def wave (A B : ℝ) (z : ℕ) (p q s : ℝ) (i j : ℕ) :=
  (multiplier z i*(oddBoxTop A i ^ p*dyadicRatio s^i)) *
  (multiplier z j*(oddBoxTop B j ^ q*dyadicRatio s^j))

theorem discount_geom (i : ℕ) : discount i = dyadicRatio (1/4)^i := by
  unfold discount dyadicRatio
  rw [←Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ) _,Real.rpow_mul_natCast (by norm_num)]

theorem axis_cost_nonneg (z : ℕ) (p : ℝ) (hp : 0<p) : 0 ≤ axisCost (z.gcd 210) p := by
  have r0 : 0 ≤ dyadicRatio p := Real.rpow_nonneg (by norm_num) _
  have r1 : dyadicRatio p < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact add_nonneg (sum_nonneg (fun j _ => mul_nonneg (profile_nonneg z j) (pow_nonneg r0 _)))
    (div_nonneg (mul_nonneg zero_le_one (pow_nonneg r0 _)) (sub_pos.mpr r1).le)

theorem separable_axis (J : Finset ℕ) (N z : ℕ) (sq : Squarefree z) (hz : z ≤ N) (A p s : ℝ)
    (a0 : 0 ≤ A) (ps : 0<p+s) :
    (∑ i∈J, multiplier z i*(oddBoxTop A i^p*dyadicRatio s^i)) ≤
      A^p*(Real.sqrt (excess N z)*axisCost (z.gcd 210) (p+s)) := by
  have rat : dyadicRatio p * dyadicRatio s = dyadicRatio (p+s) := by
    unfold dyadicRatio;rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)];congr 1;ring
  have eq (i : ℕ) : multiplier z i*(oddBoxTop A i^p*dyadicRatio s^i) =
      A^p*(multiplier z i*dyadicRatio (p+s)^i) := by
    rw [dyadic_monomial A i p a0,←rat,mul_pow];ring
  simp_rw [eq]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (profile_axis N z sq hz J (p+s) ps) (Real.rpow_nonneg a0 _)

/-- All four rectangle waves reduce to one positive two-axis estimate. For
the stationary wave s=1/4, so the dyadic exponents become 1/2 and 1. -/
theorem separable_grid (I J : Finset ℕ) (N z : ℕ) (sq : Squarefree z) (hz : z≤N) (A B p q s : ℝ)
    (a0 : 0≤A) (b0 : 0≤B) (ps : 0<p+s) (qs : 0<q+s) :
    (∑ i∈I, ∑ j∈J, wave A B z p q s i j) ≤
      A^p*B^q*excess N z*(axisCost (z.gcd 210) (p+s)*axisCost (z.gcd 210) (q+s)) := by
  unfold wave
  simp_rw [←mul_sum];rw [←sum_mul]
  have costp := axis_cost_nonneg z (p+s) ps
  have costq := axis_cost_nonneg z (q+s) qs
  have nr : 0≤dyadicRatio s := Real.rpow_nonneg (by norm_num) _
  have bb : ∀ j : ℕ, 0≤oddBoxTop B j := by intro j;unfold oddBoxTop;positivity
  have aa := separable_axis I N z sq hz A p s a0 ps
  have ab := separable_axis J N z sq hz B q s b0 qs
  apply (mul_le_mul aa ab (sum_nonneg (fun j _ => mul_nonneg (multiplier_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg (bb j) q) (pow_nonneg nr _)))) (by positivity)).trans_eq
  have ep := zero_le_one.trans (excess_ge_one N z)
  calc
    _ = A^p*B^q*(Real.sqrt (excess N z))^2*(axisCost (z.gcd 210) (p+s)*axisCost (z.gcd 210) (q+s)) := by ring
    _ = _ := by rw [Real.sq_sqrt ep]

#print axioms separable_grid
end
end ClosedCusp.Block16
