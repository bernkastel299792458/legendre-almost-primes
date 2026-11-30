import LegendreP2.Skeleton.Oscillation
import LegendreP2.Vaaler.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! The weight and the positive frequency indices in R4's Vaaler approximation
as used by F5 and by the statement of B1 in the oscillation skeleton. -/

namespace LegendreP2.Proofs.G17
open scoped BigOperators

theorem weight_eq_vaalerW (z : ℝ) : Vaaler.weight z = Skeleton.vaalerW z :=
  add_comm _ _

theorem sum_range_shift {α : Type*} [AddCommMonoid α] (K : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range K, f (j+1)) = ∑ k ∈ Finset.Icc 1 K, f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), ih]

end LegendreP2.Proofs.G17
