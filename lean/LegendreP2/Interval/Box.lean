module

public import Mathlib.Basic.Real.Basic

/-! # Rational closed intervals for real certificate arithmetic

Blueprint §2, C0. The semantics allow empty intervals. Computation uses two
rationals, and the membership predicate is only used in soundness proofs.
-/

@[expose] public section

namespace LegendreP2.Interval

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

instance : Membership ℝ Box where
  mem I x := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

namespace Box

theorem mem_iff {x : ℝ} {I : Box} : x ∈ I ↔ (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) := Iff.rfl

def point (q : ℚ) : Box := ⟨q, q⟩

theorem point_sound (q : ℚ) : (q : ℝ) ∈ point q := ⟨le_rfl, le_rfl⟩

end Box
end LegendreP2.Interval
