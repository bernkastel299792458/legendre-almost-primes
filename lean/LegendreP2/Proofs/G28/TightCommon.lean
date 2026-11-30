import LegendreP2.Skeleton.Bands

/-! S7 EXTENSION_PROOF §4. Frozen row and decimal scale for the [339,340] Abel steps. -/
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G28

def tightRow : BandRow := s7Rows[0]

def tightScaled (k : ℕ) : ℚ := (k : ℚ) / 1000000000000000

def tightStep (lo hi : ℚ) (height error logUpper : ℕ) : AbelStep :=
  ⟨lo, hi, tightScaled height, tightScaled error, tightScaled logUpper⟩

end LegendreP2.Proofs.G28
