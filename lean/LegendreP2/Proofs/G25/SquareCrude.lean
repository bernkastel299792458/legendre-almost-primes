import LegendreP2.Proofs.G25.SquarePrice

/-! S9 §5. For a fixed small square the individual smoothed lattice bounds
give an error in terms of the sum of the support indices. This avoids the
periodic moment tables in cells whose window is sufficiently long. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

theorem squarePhase_le_supportMoment (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (S : Finset ℕ) (hS : divClosed S) :
    |squarePhase r n q S| ≤ (q:ℝ)/(4*r.delta*(2*n)) * (∑ i ∈ S, (i:ℝ))^2 := by
  let E (d : ℕ) := latticeError ((n:ℝ)^2) (2*n) ((q*d:ℕ):ℝ) 0 r.delta
  let w := selbergCoeff S
  let K := (q:ℝ)/(4*r.delta*(2*n))
  have hcoef := (sq.optimal S hS).2.1
  have hpos : 0 < (4:ℝ)*r.delta*(2*n) := by have := hd.1; positivity
  have element (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      |w i * w j * E (Nat.lcm i j)| ≤ K * i * j := by
    have hli := (hS.2.1 i hi).1
    have hlj := (hS.2.1 j hj).1
    have hl := Nat.lcm_pos hli hlj
    have hs := (sq.smooth ((n:ℝ)^2) (2*n) ((q*Nat.lcm i j:ℕ):ℝ) 0 r.delta
      (by positivity) (Nat.cast_pos.mpr (Nat.mul_pos hq hl)) hd).trans (min_le_right _ _)
    have hc : |w i| * |w j| ≤ 1 := (mul_le_mul (hcoef i hi) (hcoef j hj)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hm : ((Nat.lcm i j:ℕ):ℝ) ≤ (i:ℝ)*j := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hli hlj) (Nat.lcm_dvd_mul i j)
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 1 * |E (Nat.lcm i j)| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ ((q*(Nat.lcm i j):ℕ):ℝ)/(4*r.delta*(2*n)) := by simpa only [one_mul] using hs
      _ ≤ ((q:ℝ)*((i:ℝ)*j))/(4*r.delta*(2*n)) := by
        rw [Nat.cast_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) hpos.le
      _ = K*i*j := by dsimp only [K]; ring
  change |∑ d ∈ lcmSupport S, lcmCoeff S w d * E d| ≤ K * _
  rw [← sq.lcm S w E]
  calc
    _ ≤ ∑ i ∈ S, |∑ j ∈ S, w i * w j * E (Nat.lcm i j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, K*i*j := by
      apply sum_le_sum
      intro i hi
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => element i hi j hj))
    _ = _ := by simp only [← mul_sum, ← sum_mul, pow_two, mul_assoc]

/-- At an integral radius R the support lies in [0,R). Its first moment is
at most R²/2, before imposing either squarefreeness or the prime cutoff. -/
theorem squarePhase_le_crude (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2)
    (R : ℕ) (hR : 1 < R) (C : ℝ) :
    |squarePhase r n q (gramSupport (R:ℝ) C)| ≤
      (q:ℝ)/(4*r.delta*(2*n))*((R:ℝ)^2/2)^2 := by
  let S := gramSupport (R:ℝ) C
  have one : 1 ∈ S := by
    have hr : 1 < (R:ℝ) := by exact_mod_cast hR
    simpa [S, gramSupport, Nat.lt_ceil] using hr
  have closed : divClosed S := by
    refine ⟨one, fun d hd => ⟨(mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2.1⟩, ?_⟩
    intro d hd e hed
    obtain ⟨hdr,hdpos,hsf,hpr⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hdpos hed).trans_lt (mem_range.mp hdr)),
      Nat.pos_of_dvd_of_pos hed hdpos, hsf.squarefree_of_dvd hed,
      fun p hp => hpr p (Nat.primeFactors_mono hed hdpos.ne' hp)⟩
  have hsub : S ⊆ range R := by
    intro d hd
    simpa only [Nat.ceil_natCast] using (mem_filter.mp hd).1
  have hsum : (∑ i ∈ S, i)*2 ≤ R^2 := calc
    _ ≤ (∑ i ∈ range R, i)*2 := Nat.mul_le_mul_right _ (sum_le_sum_of_subset_of_nonneg
      hsub (fun i _ _ => Nat.zero_le i))
    _ = R*(R-1) := sum_range_id_mul_two R
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_left R (Nat.sub_le R 1)
  have hsum' : (∑ i ∈ S, (i:ℝ)) * 2 ≤ (R:ℝ)^2 := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_pow] using
      ((Nat.cast_le (α := ℝ)).mpr hsum)
  refine (squarePhase_le_supportMoment sq r n q hn hq hd S closed).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by have := hd.1; positivity)
  exact pow_le_pow_left₀ (sum_nonneg (fun i _ => Nat.cast_nonneg i)) (by linarith only [hsum']) 2

end
end LegendreP2.Proofs.G25
