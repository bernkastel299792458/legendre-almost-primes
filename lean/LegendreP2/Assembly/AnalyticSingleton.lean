import LegendreP2.Proofs.G12.OptimalSquare
import LegendreP2.Proofs.G12.Support
import LegendreP2.Greaves.Singleton

/-! S1 WEIGHTS §4. Connect the supported divisor polynomial to the two
exclusive quotient events. Adapted from H25.WheelSquareSingleton. G12.JointSingleton checks
the statement but contains no theorem declaration. -/
namespace LegendreP2.Assembly
open LegendreP2.Skeleton LegendreP2.Proofs Finset

theorem joint_singleton : type_of% Skeleton.joint_singleton := by
  classical
  intro k hk q v hv hq R C K hR hC hK
  let P : LegendreP2.Greaves.Params := ⟨k.D,k.g,k.U,k.V,k.z,k.Z⟩
  let S := gramSupport R C
  let w := selbergCoeff S
  let B := primeBand v k.z (k.cut q)
  have h1 : w 1 = 1 := (G12.optimal_square S (G12.support_divClosed hR)).1
  have hK0 : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hK
  have sum_at (f : ℕ → ℝ) {p : ℕ} (hp : p ∈ B) (hs : LegendreP2.Greaves.Rough (v/p) q) :
      (∑ j ∈ B, f j * siftIndicator (v/j) q) = f p := by
    rw [sum_eq_single_of_mem p hp]
    · change ∀ j ∈ (v/p).primeFactors, (q:ℝ) ≤ (j:ℝ) at hs
      simp only [siftIndicator, if_pos hs, mul_one]
    · intro j hj hne
      have hn : ¬ LegendreP2.Greaves.Rough (v/j) q :=
        fun h => hne (LegendreP2.Greaves.mark_unique P hq.2.1 hj hp h)
      change ¬ ∀ t ∈ (v/j).primeFactors, (q:ℝ) ≤ (t:ℝ) at hn
      simp only [siftIndicator, if_neg hn, mul_zero]
  change _ * _ + (∑ p ∈ B, k.w p * siftIndicator (v/p) q) ≤
    K*(divisorPoly S w v)^2 + ∑ p ∈ B, _ * siftIndicator (v/p) q
  by_cases he : ∃ p ∈ B, LegendreP2.Greaves.Rough (v/p) q
  · obtain ⟨p,hp,hs⟩ := he
    have hnot := LegendreP2.Greaves.mark_exclusive P hp
    change ¬ ∀ t ∈ v.primeFactors, k.cut q ≤ (t:ℝ) at hnot
    obtain ⟨pf,_,_⟩ := mem_filter.mp hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pf
    have cq := hC.2.trans (P.cut_le hq.2.1)
    have sc : siftIndicator (v/p) C = 1 := by
      apply if_pos
      exact fun j hj => cq.trans (hs j hj)
    have poly := G12.poly_of_singleton h1 hR pp dv sc hv
    rw [sum_at k.w hp hs, sum_at _ hp hs, poly]
    simp only [siftIndicator,if_neg hnot,mul_zero,zero_add]
    linarith only [le_max_right 0 (k.w p - K*(1+(if p ∈ S then w p else 0))^2)]
  · have sum_zero (f : ℕ → ℝ) : (∑ p ∈ B, f p * siftIndicator (v/p) q) = 0 := by
      apply sum_eq_zero
      intro p hp
      have hn : ¬ ∀ t ∈ (v/p).primeFactors, (q:ℝ) ≤ (t:ℝ) := fun hr => he ⟨p,hp,hr⟩
      simp only [siftIndicator,if_neg hn,mul_zero]
    rw [sum_zero, sum_zero, add_zero, add_zero]
    by_cases hs : ∀ p ∈ v.primeFactors, k.cut q ≤ (p:ℝ)
    · have hsC : siftIndicator v C = 1 := if_pos (fun p hp => hC.2.trans (hs p hp))
      rw [G12.poly_of_sifted h1 hR hsC hv]
      simpa only [siftIndicator,if_pos hs,mul_one,one_pow] using hK
    · simpa only [siftIndicator,if_neg hs,mul_zero] using mul_nonneg hK0 (sq_nonneg (divisorPoly S w v))

end LegendreP2.Assembly