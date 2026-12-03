import PrimeAlternative.SmoothSquares.Estimate

namespace PrimeAlternative.SmoothSquares
open LegendreP2.Skeleton LegendreP2.Proofs H28 G28 Real Finset MovingLcm
noncomputable section

def finiteFactor (p : Profile) (depth : ℕ) (i : Fin 4) :=
  p.fee (ge58Ratio (geP4 i))*(∑ k∈range depth,ge58Ratio (geQ4 i)^k)

theorem window_depth (Q : Finset ℕ) (ell lo hi : ℝ) (d : ℕ)
    (width : ell*(hi-lo)<(69/100)*(d:ℝ))
    (support : ∀ q∈Q,q.Prime ∧ exp (ell*lo) ≤ q ∧ (q:ℝ) < exp (ell*hi)) :
    Q.image (oddBin (exp (ell*hi))) ⊆ range d := by
  have lg : (69/100:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have w:=width.trans_le (mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg d))
  have h:=exp_lt_exp.mpr (show ell*hi<ell*lo+(d:ℝ)*log 2 by linarith only [w])
  rw [exp_add,exp_nat_mul,exp_log (by norm_num : 0<(2:ℝ))] at h
  exact dyadic_depth Q _ _ d h fun q hq=>⟨(support q hq).1.pos,(support q hq).2.1,(support q hq).2.2.le⟩

theorem finite_moment (p : Profile) (I J : Finset ℕ) {T R : ℝ} (tp : 0 ≤ T) (rp : 0 ≤ R)
    (pos : ∀ j,0 ≤ (p.bin j).2) (tailpos : 0 ≤ p.tail) (depth : ℕ) (inside : I⊆range depth)
    (i : Fin 4) : lcmGridMonomial true T R (fun j=>((p.bin j).2:ℝ)) I J
      ((geP4 i:ℝ)/4) ((geQ4 i:ℝ)/4) ≤
      (T^((geQ4 i:ℝ)/4)*R^((geP4 i:ℝ)/4))*(finiteFactor p depth i:ℝ) := by
  obtain ⟨⟨pp,pr,p1⟩,⟨qp,qr,q1⟩⟩ := quarter i
  let P:ℝ:=(geP4 i:ℝ)/4
  let Q:ℝ:=(geQ4 i:ℝ)/4
  have b0 : 0≤dyadicRatio P := Real.rpow_nonneg (by norm_num) _
  have a0 : 0≤dyadicRatio Q := Real.rpow_nonneg (by norm_num) _
  have a1 : dyadicRatio Q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr qp)
  have cap := axis_sum p J _ _ (z:=1) zero_le_one pos tailpos b0 pr p1
  simp only [one_pow,one_mul] at cap
  have hh (j : ℕ) : 0≤((p.bin j).2:ℝ) := Rat.cast_nonneg.mpr (pos j)
  have non := (sum_nonneg (fun j (_ : j∈J)=>mul_nonneg (hh j) (pow_nonneg b0 j))).trans cap
  have gsum : primeGeom Q depth=∑k∈range depth,dyadicRatio Q^k :=
     ((eq_div_iff (sub_pos.mpr a1).ne').mpr (geom_sum_mul_neg _ _)).symm
  have prime : primeGeom Q depth ≤ ((∑ k∈range depth,ge58Ratio (geQ4 i)^k:ℚ):ℝ) := by
    rw [gsum];push_cast
    exact sum_le_sum (fun k _=>pow_le_pow_left₀ a0 qr k)
  rw [lcmMonomialSwap]
  apply (lcmMonomialBound T R _ _ _ I J _ tp rp qp inside (fun j _=>hh j) _ cap).trans
  have right:=mul_le_mul_of_nonneg_right prime non
  have space : 0≤T^Q*R^P := mul_nonneg (Real.rpow_nonneg tp _) (Real.rpow_nonneg rp _)
  unfold finiteFactor
  push_cast only [Rat.cast_mul]
  linear_combination mul_le_mul_of_nonneg_left right space

#print axioms finite_moment
end
end PrimeAlternative.SmoothSquares
