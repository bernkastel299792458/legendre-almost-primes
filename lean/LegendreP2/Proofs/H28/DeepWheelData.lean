import LegendreP2.Proofs.H28.MeanPrefix
/-! A wheel-prefix bound for the eight-fold divisor convolution in a deep lcm box. -/
namespace LegendreP2.Proofs.H28
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def deepWheelWeight : ℕ → ℚ
  | 1 => 1
  | 2 => 9
  | 3 => 9
  | 5 => 9
  | 6 => 81
  | 7 => 9
  | 10 => 81
  | 14 => 81
  | 15 => 81
  | 21 => 81
  | 30 => 729
  | 35 => 81
  | 42 => 729
  | 70 => 729
  | 105 => 729
  | 210 => 6561
  | _ => 0
def deepWheelCap : ℚ := 559/10

theorem deepWeight_value : ∀ s ∈ (210:ℕ).divisors, deepWheelWeight s = (9:ℚ)^s.primeFactors.card := by decide +kernel
theorem deepWeight_nonneg : ∀ s ∈ (210:ℕ).divisors, 0 ≤ deepWheelWeight s := by decide +kernel
theorem deepWheel_bound (N : ℕ) : classPrefix deepWheelWeight N ≤ deepWheelCap*N :=
  classPrefix_all deepWheelWeight deepWheelCap 639 deepWeight_nonneg (by decide +kernel)
    (by decide +kernel) (by decide +kernel) N
#print axioms deepWheel_bound
end LegendreP2.Proofs.H28
