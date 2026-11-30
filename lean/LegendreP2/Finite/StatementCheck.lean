module
import LegendreP2.Finite.SmallRange

/-! Type check of the M1 finite-prefix statement (blueprint §5). -/

example : ∀ n : ℕ, 1 ≤ n → n < 11790 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2 :=
  LegendreP2.Finite.small_range
