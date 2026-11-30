import Mathlib

/-!
# Almost-prime Legendre statement

The target statement, written using Mathlib definitions only:
`ArithmeticFunction.cardFactors` is Mathlib's `Ω`, the number of prime factors
counted with multiplicity.
-/

open ArithmeticFunction in
/-- Between any two consecutive positive squares there is an integer with at most
two prime factors, counted with multiplicity. -/
def LegendreAlmostPrime : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ cardFactors a ≤ 2
