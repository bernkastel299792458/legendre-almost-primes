import LegendreP2.Proofs.G09.Bridge
import LegendreP2.Rosser.Sieve

/-!
# R1a · Rosser 点态筛界

对应《MANUSCRIPT_v2》§4.1 引理 4.1 和 R1 混合标签审计 §1。
把筛素数集的子集求和改写成筛积的约数求和，应用 F7 的点态不等式。
-/

noncomputable section

open Finset LegendreP2.Skeleton

namespace LegendreP2.Proofs.G09

private theorem divisorSum_eq_treeAt (side : TreeSide) (P : Finset ℕ) (t : ℕ → ℝ)
    (Y : ℝ) (m : ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (· ∣ m),
      Rosser.rosserWeight P (isUpper side) t (Real.log Y) d) = treeAt side P t Y m := by
  classical
  rw [sum_filter, Rosser.sum_divisors_eq_powerset P hp]
  unfold treeAt
  apply sum_congr rfl
  intro S hS
  rw [Rosser.rosserWeight_prod P hp _ _ _ (mem_powerset.mp hS), subsetCoeff_eq_weight]

theorem rosser_pointwise (P : Finset ℕ) (t : ℕ → ℝ) (Y : ℝ) (m : ℕ)
    (hp : ∀ p ∈ P, p.Prime) :
    fixedLower P t Y m ≤ treeIndicator P m ∧
      treeIndicator P m ≤ treeAt .upper P t Y m := by
  rw [fixedLower, ← divisorSum_eq_treeAt .lower P t Y m hp, ← divisorSum_eq_treeAt .upper P t Y m hp]
  exact Rosser.pointwise_sieve P hp t Y m

end LegendreP2.Proofs.G09
