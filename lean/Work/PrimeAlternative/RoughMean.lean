import PrimeAlternative.H28Source.FreqGECommonFactors
import LegendreP2.Proofs.G12.Support
import LegendreP2.Proofs.H25.WheelSquareAPI

namespace PrimeAlternative.RayTransform
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28 H28
noncomputable section

abbrev coarseWeight := geDataWeight (1:ℚ)

theorem roughMean (R C : ℝ) (hR : 1<R) :
    GEMeanReceipt R C (fun _ _ => (gram (gramSupport R C))^2) := by
  let S := gramSupport R C
  let G := gram S
  intro k j N _ J loc
  by_cases hk : k=0
  · subst k
    have emp : J=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨_,hp,_,_⟩ := mem_filter.mp (loc u hu).1
      simp at hp
    simp [emp]
  have kp : 0 < k := Nat.pos_of_ne_zero hk
  have kt : (0:ℝ)<k.totient := by exact_mod_cast Nat.totient_pos.mpr kp
  have kr : (1:ℝ) ≤ (k:ℝ)/k.totient := (one_le_div kt).mpr (by exact_mod_cast Nat.totient_le k)
  have opt := (H25.squareAPI.optimal S (G12.support_divClosed hR)).2.1
  have sz : J ⊆ Icc 1 N := by
    intro u hu
    obtain ⟨h,_,hN⟩ := loc u hu
    obtain ⟨_,p,_,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨pos_of_mul_pos_right p (Nat.zero_le _),hN⟩
  have count := card_le_card sz
  simp only [Nat.card_Icc,add_tsub_cancel_right] at count
  have sums : (∑ u∈J, (selbergCoeff S (k*u))^2) ≤ (N:ℝ) := by
    apply le_trans (b := ∑ _u∈J, (1:ℝ))
    · apply sum_le_sum
      intro u hu
      have v := pow_le_pow_left₀ (abs_nonneg _) (opt (k*u) (loc u hu).1) 2
      simpa only [sq_abs,one_pow] using v
    · simpa using (show (J.card:ℝ) ≤ N by exact_mod_cast count)
  have pow := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) kr 2
  change G^2*_ ≤ ((k:ℝ)/k.totient)^2*(G^2*1.0715)*N
  have m := mul_le_mul_of_nonneg_left sums (sq_nonneg G)
  have m' := mul_le_mul_of_nonneg_right pow (show 0 ≤ G^2*1.0715*(N:ℝ) by positivity)
  nlinarith only [m,m',mul_nonneg (sq_nonneg G) (Nat.cast_nonneg (α:=ℝ) N)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem smallChecks : ∀ d ∈ (210:ℕ).divisors, ∀ j ∈ range 12,
    ((d:ℚ)/d.totient)^2*(2143/2000) ≤ ((55/(1:ℚ))*ge58Amplitude d j)^2 := by decide +kernel

theorem head (G : ℝ) (d : ℕ) (hd : d∈(210:ℕ).divisors) (j : ℕ) (hj : j<12) :
    ((d:ℝ)/d.totient)^2 * (G^2*1.0715) ≤ (G*coarseWeight d j)^2 := by
  have a := (Rat.cast_le (K:=ℝ)).mpr (smallChecks d hd j (mem_range.mpr hj))
  push_cast at a
  rw [show coarseWeight d j = ((55/(1:ℚ))*(ge58Amplitude d j:ℝ)) by
    simp [coarseWeight,geDataWeight,hj]]
  nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg G)]

theorem w0 (d j : ℕ) : 0 ≤ coarseWeight d j := by
  unfold coarseWeight geDataWeight
  split
  · unfold ge58Amplitude; push_cast; positivity
  · norm_num

theorem spatial (i : Fin 4) :
    gePairFactor ((geA4 i:ℝ)/4) ((geB4 i:ℝ)/4) (geShape coarseWeight i) ≤ 2100 := by
  apply (geSpatialBound (1:ℚ) (by norm_num) i).trans
  have r : geSpatialQ (1:ℚ) i ≤ 2100 := by fin_cases i <;> decide +kernel
  exact_mod_cast r

#print axioms roughMean
#print axioms spatial
end
end PrimeAlternative.RayTransform


