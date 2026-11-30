import LegendreP2.Proofs.G09.Bridge
import LegendreP2.Rosser.Boundary

/-! R1b. The first-failure identity for fixed tags in the hybrid audit §1
and Manuscript §4.1, formula (4.2). -/

open Classical Finset LegendreP2.Skeleton

namespace LegendreP2.Proofs.G09

private theorem boundary_iff_min (side : TreeSide) (t : ℕ → ℝ) (Y : ℝ)
    (S : Finset ℕ) (hS : S.Nonempty) :
    Rosser.boundary (isUpper side) t (Real.log Y) S ↔
      ¬ kept side t Y S ∧ kept side t Y (S.erase (S.min' hS)) := by
  simp only [kept_iff_supported]
  constructor
  · rintro ⟨q, hq, hmin, hparent, hfail⟩
    have he : q = S.min' hS :=
      le_antisymm (hmin _ (S.min'_mem hS)) (S.min'_le q hq)
    exact ⟨hfail, he ▸ hparent⟩
  · rintro ⟨hfail, hparent⟩
    exact ⟨S.min' hS, S.min'_mem hS, fun q hq => S.min'_le q hq, hparent, hfail⟩

private theorem boundaryMass_eq_sum (side : TreeSide) (P : Finset ℕ)
    (t : ℕ → ℝ) (Y : ℝ) :
    boundaryMass side P t Y =
      ∑ S ∈ P.powerset.filter (Rosser.boundary (isUpper side) t (Real.log Y)),
        Rosser.boundaryMass P S (fun p => 1 / (p : ℝ)) := by
  rw [boundaryMass, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hS : S.Nonempty
  · simp only [dite_eq_left hS, ← boundary_iff_min side t Y S hS]
    by_cases hb : Rosser.boundary (isUpper side) t (Real.log Y) S
    · simp only [ite_eq_left hb, Rosser.boundaryMass_eq_min P S _ hS,
        div_eq_mul_inv, one_mul, prod_inv_distrib]
      exact mul_comm _ _
    · simp only [ite_eq_right hb]
  · have hb : ¬ Rosser.boundary (isUpper side) t (Real.log Y) S := by
      rintro ⟨q, hq, _⟩
      exact hS ⟨q, hq⟩
    simp only [dite_eq_right hS, ite_eq_right hb]

theorem first_failure (side : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ)
    (hp : ∀ p ∈ P, p.Prime) :
    densityMain side P t Y = (∏ p ∈ P, (1-1/(p : ℝ))) +
      (if side = .upper then 1 else -1) * boundaryMass side P t Y := by
  -- The finite density identity holds for arbitrary weights and needs no primality.
  clear hp
  have hsign : (if isUpper side then (1 : ℝ) else -1) =
      (if side = .upper then 1 else -1) := by cases side <;> rfl
  rw [boundaryMass_eq_sum]
  simpa only [densityMain, subsetCoeff_eq_weight, div_eq_mul_inv, one_mul,
    prod_inv_distrib, hsign] using
    Rosser.first_failure (isUpper side) t (Real.log Y) P (fun p => 1 / (p : ℝ))

end LegendreP2.Proofs.G09
