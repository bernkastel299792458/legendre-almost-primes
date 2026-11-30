import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Rosser.Basic

/-! 手稿 §4.1 式 (4.1)：将骨架的上下树、降序前缀检验及其带符号权对应到 F7。 -/

namespace LegendreP2.Proofs.G09

open Skeleton

/-- F7 uses `true` for the upper tree, which tests odd ranks. -/
def isUpper : TreeSide → Bool
  | .lower => false
  | .upper => true

theorem kept_iff_supported (side : TreeSide) (t : ℕ → ℝ) (Y : ℝ) (S : Finset ℕ) :
    kept side t Y S ↔ Rosser.supported (isUpper side) t (Real.log Y) S := by
  cases side <;> simp [kept, tested, Rosser.supported, Rosser.checked, Rosser.above,
    isUpper, Nat.even_iff, Nat.odd_iff]

theorem subsetCoeff_eq_weight (side : TreeSide) (t : ℕ → ℝ) (Y : ℝ) (S : Finset ℕ) :
    subsetCoeff side t Y S = Rosser.weight (isUpper side) t (Real.log Y) S := by
  classical
  simp only [subsetCoeff, Rosser.weight, kept_iff_supported]

end LegendreP2.Proofs.G09
