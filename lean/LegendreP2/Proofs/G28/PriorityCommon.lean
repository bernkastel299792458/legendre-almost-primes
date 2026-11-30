import LegendreP2.Proofs.G28.Priorities

/-! S8 CERT_S8 §3 and S5 ASSEMBLY §4. The three priority tables use
the same outward rounding unit for heights, endpoint errors and logarithms. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def priorityScaled (k : ℕ) : ℚ := (k : ℚ) / 10^18

def priorityStep (lo hi : ℚ) (height err logUpper : ℕ) : AbelStep :=
  ⟨lo, hi, priorityScaled height, priorityScaled err, priorityScaled logUpper⟩

end LegendreP2.Proofs.G28
