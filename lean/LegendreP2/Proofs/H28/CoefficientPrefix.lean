import LegendreP2.Proofs.H28.CoefficientFactor
import LegendreP2.Proofs.H28.Interfaces

/-! S7 JOINT_PROOF, local dyadic weights. Every divisor in the cell
has a complementary squarefree integer in a finite coprime prefix. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

def coprimePrefix (m t : ℕ) : ℚ :=
  ∑ k ∈ (range m).filter (fun k => 0<k ∧ Squarefree k ∧ t.Coprime k), (k.totient:ℚ)⁻¹

theorem coefficientPrefix {R C : ℝ} (hR : 1 < R) (d t m : ℕ) (dt : t ∣ d)
    (hd : d ∈ gramSupport R C) (bound : R ≤ (d:ℝ)*m) :
    |selbergCoeff (gramSupport R C) d| * gram (gramSupport R C) ≤
      ((d:ℝ)/d.totient)*(coprimePrefix m t:ℝ) := by
  have pos := (mem_filter.mp hd).2.1
  let S := (gramSupport (R/d) C).filter (d.Coprime ·)
  let F := (range m).filter (fun k => 0<k ∧ Squarefree k ∧ t.Coprime k)
  have inc : S ⊆ F := by
    intro k hk
    obtain ⟨h,cop⟩ := mem_filter.mp hk
    obtain ⟨rg,kpos,sq,_⟩ := mem_filter.mp h
    have small := Nat.lt_ceil.mp (mem_range.mp rg)
    have dp : 0 < (d:ℝ) := by exact_mod_cast pos
    have km : (k:ℝ) < m := small.trans_le ((div_le_iff₀ dp).mpr (by simpa only [mul_comm] using bound))
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast km),kpos,sq,cop.of_dvd_left dt⟩
  apply (coefficientFactor R C d pos hR).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold coprimePrefix
  push_cast
  exact sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by positivity)

theorem coefficientCap {R C D : ℝ} (hR : 1 < R) (d t m : ℕ) (dt : t ∣ d)
    (hd : d ∈ gramSupport R C) (bound : R ≤ (d:ℝ)*m)
    (Dpos : 0 < D) (g : D ≤ gram (gramSupport R C)) :
    |selbergCoeff (gramSupport R C) d| ≤ min 1 (((d:ℝ)/d.totient)*(coprimePrefix m t:ℝ)/D) := by
  refine le_min ((selberg.optimal _ (G12.support_divClosed hR)).2.1 d hd) ?_
  exact (le_div_iff₀ Dpos).mpr ((mul_le_mul_of_nonneg_left g (abs_nonneg _)).trans
    (coefficientPrefix hR d t m dt hd bound))

#print axioms coefficientPrefix
#print axioms coefficientCap
end
end LegendreP2.Proofs.H28
