import PrimeAlternative.MovingRankCore
import PrimeAlternative.LcmBin

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

theorem energy_of_means
    (plain : ∀ d, (d=1 ∨ d=2 ∨ d=4) → RankPlain d (rankMeans d 12))
    (marked : ∀ d i, (d=1 ∨ d=2 ∨ d=4) → i<12 → RankMarked d (2^(i+1)) (rankMeans d i))
    (p : Profile) (R C : ℝ) (r : 1 < R) (z : ℝ) (zp : 1 ≤ z) (g u top : ℚ)
    (gp : 0 < g) (up : 0 ≤ u) (tp : 0 ≤ top) (gram : (g:ℝ) ≤ gram (gramSupport R C))
    (logar : log R+1 ≤ z*(u:ℝ)) (rmax : R^2 ≤ exp (z*top)) (ok : verified p g u top=true)
    (j : ℕ) (T : Finset ℕ)
    (box : ∀ m∈T,m∈lcmSupport (gramSupport R C) ∧ R^2/2^j/2<(m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j) :
    (∑ m∈T,(lcmCoeff (gramSupport R C) (selbergCoeff (gramSupport R C)) m)^2) ≤
      (z^4*((p.bin j).2:ℝ))^2*oddBoxTop (R^2) j := by
  obtain ⟨hp,q,head⟩ := of_decide_eq_true ok
  have deep := deep_scaled R C r z zp top p.tail tp hp rmax q j T box
  by_cases b : j < p.head.size
  · obtain ⟨_,h⟩ := head j (mem_range.mpr b)
    by_cases d : (p.bin j).1=0
    · rw [if_pos d] at h
      have m := mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr h) (pow_nonneg (zero_le_one.trans zp) 4)
      have pay := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (zero_le_one.trans zp) 4) (Rat.cast_nonneg.mpr hp)) m 2
      exact deep.trans (mul_le_mul_of_nonneg_right pay (by dsimp [oddBoxTop];positivity))
    · rw [if_neg d] at h
      exact rank_scaled_of_means R C r z zp g u _ gp up (bin0 p ok j) gram logar _ j h.1 (plain _ h.1) (fun i=>marked _ i h.1) h.2 T (fun m hm=>(box m hm).2.1)
  · rw [after p j (Nat.le_of_not_lt b)]
    exact deep

#print axioms energy_of_means
end
end PrimeAlternative.MovingLcm

