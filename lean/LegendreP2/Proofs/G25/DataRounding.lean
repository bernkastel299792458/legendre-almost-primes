import LegendreP2.Skeleton.BandsLedger

/-! S9 §5. Round single-knot and log-increment fees upward on one common grid.
The soundness proofs for real logarithms and the prime-estimate tiers are in Knots. -/
namespace LegendreP2.Proofs.G25

def knotRound (q : ℚ) : ℚ := (⌈(10^20 : ℚ) * q⌉ : ℤ) / (10^20 : ℚ)

def knotLogUpper (lo hi : ℚ) : ℚ :=
  let t := (hi - lo) / (hi + lo)
  knotRound (2 * (t + t^3/3 + t^5/5 + t^7/(1-t^2)))

def knotTierError (t : ℚ) : ℚ :=
  let c : ℚ := if 23 ≤ t then 21/100 else if 11 ≤ t then 1 else 5/2
  knotRound (c / t^3)

end LegendreP2.Proofs.G25
