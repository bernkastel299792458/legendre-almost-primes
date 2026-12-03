import LegendreP2.Proofs.H28.RayPlan
import LegendreP2.Proofs.G13.FullGram

/-! S5 ASSEMBLY, terminal absolute blocks 114–117. The design has
equal radius and cutoff on all four blocks. Freeze the full-Gram
intercept at 950 while retaining the linear growth on the whole ray. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28
noncomputable section

def fixedGramIntercept (x : ℝ) := max 0 (1.332 - 12*Real.exp (-x/3))

theorem fullGramRay (t x : ℝ) (ht : 0 ≤ t) (hx : t ≤ x) :
    x + fixedGramIntercept t ≤ gram (gramSupport (Real.exp x) (Real.exp x)) := by
  have h := G13.full_gram (Real.exp x) (Real.one_le_exp (ht.trans hx))
  rw [Real.log_exp, ← Real.exp_mul] at h
  have decreasing : Real.exp (x*(-(1/3:ℝ))) ≤ Real.exp (-t/3) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [fixedGramIntercept, add_max, add_zero, max_le_iff]
  exact ⟨h.1, by linarith only [h.2.2,decreasing]⟩

theorem rayBlockGram (i : Fin 4) (L : ℝ) (hL : 950 ≤ L) :
    let r : ℝ := (rayAbsoluteGeometry i).2
    let τ : ℝ := rayRow.tau
    let R := Real.exp (r*(τ*L))
    r*(τ*L) + fixedGramIntercept (r*(τ*950)) ≤ gram (gramSupport R R) := by
  dsimp only
  have h : ∀ k : Fin 4, 0 ≤ (rayAbsoluteGeometry k).2 := by decide +kernel
  have hr : (0:ℝ) ≤ (rayAbsoluteGeometry i).2 := by exact_mod_cast h i
  have hτ : (0:ℝ) ≤ rayRow.tau := by exact_mod_cast (by decide +kernel : 0 ≤ rayRow.tau)
  exact fullGramRay _ _ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hτ) hr)

#print axioms fullGramRay
#print axioms rayBlockGram
end
end LegendreP2.Proofs.H28
