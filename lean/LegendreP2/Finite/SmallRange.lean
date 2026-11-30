module
public import LegendreP2.Finite.Prefix

/-! # The finite prefix of the square-window theorem (blueprint §5, milestone M1) -/

public section

theorem LegendreP2.Finite.prime_range :
    ∀ n : ℕ, 1 ≤ n → n < 11790 →
      ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime :=
  LegendreP2.Finite.primesBelow11790

theorem LegendreP2.Finite.small_range :
    ∀ n : ℕ, 1 ≤ n → n < 11790 →
      ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 2 := by
  intro n hl hr
  exact LegendreP2.Finite.almostPrime_of_primeWindow (LegendreP2.Finite.prime_range n hl hr)
