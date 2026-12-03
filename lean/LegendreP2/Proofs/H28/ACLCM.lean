import LegendreP2.Proofs.H28.ACBoxes
import LegendreP2.Proofs.H28.FreqCharge

/-! S7 F-SQ. Real and Fejér transforms of the frozen lcm layout have
one common charge in terms of the magnitudes of the grouped coefficients. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem lcmACGrid (Q S : Finset ℕ) (a : ℕ → ℝ) (x len : ℝ) (K : ℕ)
    (hx : 0 < x) (hlen : 0 ≤ len)
    (qkey mkey : ℕ → ℕ) (C : ℕ → ℕ → SpacingBox)
    (cells : ∀ h ∈ Q.image qkey, ∀ t ∈ (lcmSupport S).image mkey,
      (C h t).valid (boxFiber Q qkey h) (boxFiber (lcmSupport S) mkey t))
    (A : FrequencyEnvelope) (M : FrequencyPower → ℝ)
    (pos : 0 ≤ A.flat ∧ 0 ≤ A.inverse ∧ 0 ≤ A.fourth)
    (mom : ∀ p, ∑ k ∈ Icc 1 K, gridTerm p K k ≤ M p)
    (sumFee : ∀ k ∈ Icc 1 K, ∀ y ∈ ({x,x+len}:Finset ℝ),
      spacingBill Q (lcmSupport S) a (lcmCoeff S (selbergCoeff S))
        qkey mkey C (k*y) ≤ A.rate k) :
    (lcmSignal Q S a).ac x len K ≤ A.charge M := by
  apply squareAC_charge _ _ _ _ _ _ pos mom
  intro k hk y hy
  have hk0 : (0:ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
  have hy0 : 0 < y := by
    rcases mem_insert.mp hy with e|e
    · simpa only [e] using hx
    · rw [mem_singleton.mp e]; linarith
  have bound (t : Bool) := (spacingGrid Q (lcmSupport S) a (lcmCoeff S (selbergCoeff S))
    (k*y) (mul_pos hk0 hy0) qkey mkey C cells t).trans (sumFee k hk y hy)
  have orig (t : Bool) := lcmSignal_frequency Q S a y k t
  constructor
  · simpa only [← orig false, Bool.false_eq_true, ite_false] using bound false
  · simpa only [← orig true, ite_true] using bound true

#print axioms lcmACGrid
end
end LegendreP2.Proofs.H28
