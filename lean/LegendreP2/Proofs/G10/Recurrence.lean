import LegendreP2.Proofs.G10.Peel
import LegendreP2.Proofs.G10.Depends
import LegendreP2.Proofs.G10.TagMass

/-! R23, R1 audit_hybrid §2. The exact prime-by-prime recursion for the
expected first-failure layers, with the largest prime integrated first. -/
noncomputable section
open Finset MeasureTheory Classical
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

private theorem kept_congr_tags (side : TreeSide) (S : Finset ℕ) (Y : ℝ) (t u : ℕ → ℝ)
    (h : ∀ p ∈ S, t p = u p) : kept side t Y S ↔ kept side u Y S := by
  have shift (p : ℕ) : (∑ q ∈ S.filter (p < ·), t q) = ∑ q ∈ S.filter (p < ·), u q :=
    sum_congr rfl (fun q hq => h q (mem_filter.mp hq).1)
  dsimp only [kept]
  constructor <;> intro hkept p hp htest
  · simpa only [← shift p, ← h p hp] using hkept p hp htest
  · simpa only [shift p, h p hp] using hkept p hp htest

private theorem boundaryTerm_depends (side : TreeSide) (P S Q : Finset ℕ) (Y : ℝ)
    (hS : S ⊆ Q) : dependsOn Q (boundaryTerm side P S Y) := by
  intro t u htu
  have h := kept_congr_tags side S Y t u (fun p hp => htu p (hS hp))
  by_cases hne : S.Nonempty
  · let p := S.min' hne
    have her := kept_congr_tags side (S.erase p) Y t u (fun q hq => htu q (hS (mem_erase.mp hq).2))
    simp only [boundaryTerm, dif_pos hne, p] at *
    simp only [h, her]
  · simp [boundaryTerm, hne]

private theorem averageTags_div (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (r : ℝ)
    (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B (fun x => F x / r) ps t = averageTags c B F ps t / r := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    rw [averageTags_cons_integral, averageTags_cons_integral]
    simp_rw [ih]
    rw [intervalIntegral.integral_div]

private theorem layer_as_mean (side : TreeSide) (c B z Y : ℝ) (j : ℕ) :
    averagedLayer side c B z Y j = tagMean c B z (fun t =>
      ∑ S ∈ (oddPrimes z).powersetCard j, boundaryTerm side (oddPrimes z) S Y t) := by
  unfold averagedLayer tagMean
  symm
  exact averageTags_sum _ _ _ _ (fun _ _ => boundaryTerm_measurable ..)
    (fun _ _ => boundaryTerm_bounded ..) _ _

/-- All preceding tests and the terminal equality convention are retained.
The smaller-prime average is at the new cutoff `p`. -/
theorem averagedLayer_recurrence (side : TreeSide) (c B z d : ℝ) (j : ℕ) :
    averagedLayer side c B z (Real.exp d) (j+2) =
      ∑ p ∈ oddPrimes z, ∫ v in (0:ℝ)..1,
        if tested side 1 → 3 * drawTag c B p v < d then
          averagedLayer (otherSide side) c B p (Real.exp (d-drawTag c B p v)) (j+1) / p
        else 0 := by
  rw [averagedLayer_peel]
  apply sum_congr rfl
  intro p hp
  rw [filter_oddPrimes z p hp]
  let I := (oddPrimes (p:ℝ)).powersetCard (j+1)
  let H := fun S => boundaryTerm side (oddPrimes z) (insert p S) (Real.exp d)
  let G := fun a (t : ℕ → ℝ) => if tested side 1 → 3*a < d then
      (∑ S ∈ I, boundaryTerm (otherSide side) (oddPrimes p) S (Real.exp (d-a)) t) / p else 0
  have he (S : Finset ℕ) (hS : S ∈ I) (t : ℕ → ℝ) : H S t =
      if tested side 1 → 3*t p < d then
        boundaryTerm (otherSide side) (oddPrimes p) S (Real.exp (d-t p)) t / p else 0 := by
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
    rw [← filter_oddPrimes z p hp] at hsub ⊢
    exact boundaryTerm_insert_largest side _ S p t d (card_pos.mp (by omega))
      (fun q hq => (mem_filter.mp (hsub hq)).2)
  have hsum : (fun t : ℕ → ℝ => G (t p) t) = fun t => ∑ S ∈ I, H S t := by
    funext t
    dsimp [G]
    by_cases ht : tested side 1 → 3*t p < d
    · rw [if_pos ht, sum_div]
      exact sum_congr rfl (fun S hS => by simpa only [if_pos ht] using (he S hS t).symm)
    · rw [if_neg ht]
      exact (sum_eq_zero fun S hS => (he S hS t).trans (if_neg ht)).symm
  have hm : Measurable (fun t : ℕ → ℝ => G (t p) t) := by
    rw [hsum]
    exact Finset.measurable_fun_sum _ (fun _ _ => boundaryTerm_measurable ..)
  choose b hb using fun S : Finset ℕ => boundaryTerm_bounded side (oddPrimes z) (insert p S) (Real.exp d)
  have hbound (t : ℕ → ℝ) : ‖G (t p) t‖ ≤ ∑ S ∈ I, b S := by
    rw [congrFun hsum t]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun S _ => hb S t))
  have hG (a : ℝ) : dependsOn (oddPrimes p) (G a) := by
    intro t u htu
    dsimp only [G]
    split
    · congr 1
      exact sum_congr rfl fun S hS => boundaryTerm_depends _ _ _ _ _
        (mem_powersetCard.mp hS).1 t u htu
    · rfl
  calc
    _ = ∑ S ∈ I, tagMean c B z (H S) := by
      refine sum_congr rfl (fun S hS => congrArg (tagMean c B z) (funext ?_))
      exact fun t => (he S hS t).symm
    _ = tagMean c B z (fun t => G (t p) t) := by
      rw [hsum]
      symm
      exact averageTags_sum I c B H (fun _ _ => boundaryTerm_measurable ..)
        (fun _ _ => boundaryTerm_bounded ..) _ _
    _ = _ := by
      rw [tagMean_largest c B z p hp G hm _ hbound hG]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [G]
      split
      · rw [layer_as_mean]
        exact averageTags_div ..
      · exact averageTags_const ..

end LegendreP2.Proofs.G10
