import LegendreP2.Proofs.H28.LcmRankinMass
import LegendreP2.Proofs.H28.FreqGeometry

/-! S7 F-SQ. Reassemble the positive factor-axis bins before squaring.
The i-th partial prefix uses only the bins from 0 through i. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

def rankPartial (a : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range (j+1), a i/(2:ℝ)^i

theorem rankPartialBound (S : Finset ℕ) (R : ℝ) (r : 0 < R) (j : ℕ) (w : ℕ → ℝ)
    (w0 : ∀ n ∈ S, 0 ≤ w n) (size : ∀ n ∈ S, 0 < n ∧ (n:ℝ)≤R)
    (a : ℕ → ℝ) (bins : ∀ i ≤ j,
      (∑ n ∈ S.filter (fun n : ℕ => oddBin R n = i), w n) ≤ oddBoxTop R i*a i) :
    (∑ n ∈ S.filter (fun n : ℕ => R/2^(j+1) < (n:ℝ)), w n) ≤ R*rankPartial a j := by
  let U := S.filter (fun n : ℕ => R/2^(j+1) < (n:ℝ))
  have indices (n : ℕ) (hn : n ∈ U) : oddBin R n ∈ range (j+1) := by
    obtain ⟨sn,lo⟩ := mem_filter.mp hn
    obtain ⟨np,up⟩ := size n sn
    have bound := (oddBin_mem R n np up).2
    apply mem_range.mpr
    by_contra! ge
    have pw : (2:ℝ)^(j+1) ≤ 2^oddBin R n := pow_le_pow_right₀ (by norm_num) ge
    have le := div_le_div_of_nonneg_left r.le (by positivity) pw
    exact lo.not_ge (bound.trans le)
  rw [← sum_fiberwise_of_maps_to indices]
  unfold rankPartial
  rw [mul_sum]
  apply sum_le_sum; intro i hi
  apply le_trans _ ((bins i (by simpa only [mem_range,Nat.lt_succ_iff] using hi)).trans_eq
    (by unfold oddBoxTop; ring))
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  · intro n hn _; exact w0 n (mem_filter.mp hn).1

theorem rankinBoxEnergy (S T : Finset ℕ) (closed : divClosed S) (w : ℕ → ℝ)
    (R t : ℝ) (j : ℕ) (r : 0 < R) (tp : 0≤t) (size : ∀ n ∈ S, (n:ℝ) < R)
    (a : ℕ → ℝ) (H : ℝ)
    (bins : ∀ i ≤ j, (∑ n ∈ S.filter (fun n : ℕ => oddBin R n = i),
      lcmColors n (fun p => (p:ℝ)^(-t))*(w n)^2) ≤ oddBoxTop R i*a i)
    (box : ∀ m ∈ T, R^2/2^j/2 < (m:ℝ))
    (bill : (2:ℝ)^j*((2:ℝ)^(j+1))^t*(rankPartial a j)^2 ≤ H^2) :
    (∑ m ∈ T, (lcmCoeff S w m)^2) ≤ H^2*(R^2/2^j) := by
  let f := fun n : ℕ => lcmColors n (fun p => (p:ℝ)^(-t))*(w n)^2
  have f0 (n : ℕ) : 0≤f n := mul_nonneg (prod_nonneg (fun p _ => by
    have := Real.rpow_nonneg (Nat.cast_nonneg p) (-t); linarith)) (sq_nonneg _)
  have mass := lcmRankinMass S closed w R ((2:ℝ)^(j+1)) t r (by positivity) tp size T
    (fun m hm => by simpa only [pow_succ,← div_div] using box m hm)
  have split := rankPartialBound S R r j f (fun n _ => f0 n) (fun n hn =>
    ⟨(closed.2.1 n hn).1,(size n hn).le⟩) a bins
  apply mass.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun n _ => f0 n)) split 2)
    (Real.rpow_nonneg (by positivity) _)).trans
  rw [show H^2*(R^2/2^j) = (R^2*H^2)/2^j by ring,le_div_iff₀ (by positivity)]
  exact (by ring : ((2:ℝ)^(j+1))^t*(R*rankPartial a j)^2*2^j =
    R^2*((2:ℝ)^j*(2^(j+1):ℝ)^t*(rankPartial a j)^2)).le.trans
      (mul_le_mul_of_nonneg_left bill (sq_nonneg R))

#print axioms rankPartialBound
#print axioms rankinBoxEnergy
end
end LegendreP2.Proofs.H28
