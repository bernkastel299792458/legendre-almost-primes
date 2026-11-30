import LegendreP2.Skeleton.SieveSquare

/-! The signed divisor weights and their lcm fibers in S7, JOINT_PROOF §I. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.G15

/-- The numerator contributed by a divisor of a squarefree Selberg index. -/
def signedDivisor (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) * d

/-- For fixed Selberg indices, collect all signed contributions with lcm `m`. -/
def localFiber (u v m : ℕ) : ℝ :=
  ∑ a ∈ u.divisors, ∑ b ∈ v.divisors,
    if Nat.lcm a b = m then signedDivisor a * signedDivisor b else 0

end LegendreP2.Proofs.G15
