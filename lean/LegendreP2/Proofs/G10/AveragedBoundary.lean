import LegendreP2.Proofs.G10.LayerInduction

/-! R23. Assemble the finite first-failure layers of R1 §2 in the exact
signature used by the skeleton's RosserAPI. -/
noncomputable section
open Finset MeasureTheory LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

private theorem sum_averaged_layers (side : TreeSide) (c B z Y K : ℝ)
    (hc : 0 < c) (hB : 3 ≤ B) (hz : 3 ≤ z) (hK : 1 ≤ K)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (hratio : PositiveRatio (if z ≤ B then fun t => min 1 (c/t)
                               else tagPotential c B) K (tagTop c B z))
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side K (Real.log Y / tagTop c B z) (oddPrimes z).card := by
  have he : (fun t => boundaryMass side (oddPrimes z) t Y) =
      (fun t => boundaryMass side (oddPrimes z) t (Real.exp (Real.log Y))) := by
    funext t
    have hk (S : Finset ℕ) : kept side t (Real.exp (Real.log Y)) S ↔ kept side t Y S := by
      simp only [kept, Real.log_exp]
    unfold boundaryMass
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : S.Nonempty
    · simp only [dif_pos h]
      let T := S.erase (S.min' h)
      by_cases hfail : ¬ kept side t Y S ∧ kept side t Y T
      · have hfail' : ¬ kept side t (Real.exp (Real.log Y)) S ∧
            kept side t (Real.exp (Real.log Y)) T := ⟨fun u => hfail.1 ((hk S).mp u), (hk T).mpr hfail.2⟩
        rw [if_pos hfail, if_pos hfail']
      · have hfail' : ¬ (¬ kept side t (Real.exp (Real.log Y)) S ∧
            kept side t (Real.exp (Real.log Y)) T) :=
          fun u => hfail ⟨fun q => u.1 ((hk S).mpr q), (hk T).mp u.2⟩
        rw [if_neg hfail, if_neg hfail']
    · simp only [dif_neg h]
  rw [he, tagMean_boundaryMass_eq_sum, layerSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hp : j % 2 = (if side = .lower then 0 else 1)
  · rw [if_pos hp]
    apply averagedLayer_le c B K hc hB hK j side z (Real.log Y) hz hglue hratio hp
    cases side <;> simp_all [lossFloor, Nat.odd_iff]
  · rw [if_neg hp, mul_zero, averagedLayer_wrong_parity _ _ _ _ _ _ hp]

theorem averaged_boundary (side : TreeSide) (c B z Y K : ℝ)
    (hc : 0 < c) (hB : 3 ≤ B) (hz : 3 ≤ z) (hK : 1 ≤ K)
    (hglue : B < z → c = Real.log B * oddEuler B)
    (hdom : ∀ p ∈ oddPrimes (min B z), Real.log p ≤ c/oddEuler p)
    (hratio : PositiveRatio (if z ≤ B then fun t => min 1 (c/t)
                               else tagPotential c B) K (tagTop c B z))
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side K (Real.log Y / tagTop c B z) (oddPrimes z).card := by
  exact sum_averaged_layers side c B z Y K hc hB hz hK hglue hratio hs

/-- Full-depth all-continuous specialization. Its ratio inequality follows
from the explicit continuous potential for every positive c. -/
theorem averaged_boundary_continuous (side : TreeSide) (c B z Y : ℝ)
    (hc : 0 < c) (hz : 3 ≤ z) (hzb : z ≤ B)
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / tagTop c B z) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) ≤
      oddEuler z * layerSum side 1 (Real.log Y / tagTop c B z) (oddPrimes z).card := by
  exact sum_averaged_layers side c B z Y 1 hc (hz.trans hzb) hz le_rfl
    (fun h => (hzb.not_gt h).elim)
    (by simpa only [if_pos hzb] using continuous_positiveRatio hc (le_refl 1) (tagTop c B z)) hs

-- Check the exact field type without importing a proof of that field.
example : type_of% LegendreP2.Skeleton.averaged_boundary := averaged_boundary

end LegendreP2.Proofs.G10
