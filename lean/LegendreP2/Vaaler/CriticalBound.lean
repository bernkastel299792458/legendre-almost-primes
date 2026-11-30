import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Finset.Card

/-! # The critical point count used in the Rolle argument of R4
If the set uses the entire degree budget, each listed root is simple. -/
namespace LegendreP2.Vaaler

def CriticalBound (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ s : Finset ℝ, (∀ x ∈ Set.Ioo (0:ℝ) 1, deriv f x = 0 → x ∈ s) ∧
    s.card ≤ 2*K ∧ (s.card = 2*K → ∀ x ∈ s, deriv (deriv f) x ≠ 0)

end LegendreP2.Vaaler