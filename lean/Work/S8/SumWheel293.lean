import SumWheelBounds
import S8.RealRows.WheelBank293D64
import Wheel.ShortSound

namespace ClosedCusp.SumWheel293
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open K1Next.SmoothPrices.SparseWheel

theorem cap (w : WheelDomain) (same : w.period = SparseTails.p293.wheel.period)
    (es ids : List (ℕ × ℕ))
    (ok : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read es ids = true) :
    w.CapTable es := by
  have known := SumWheelBounds.fromPacked _ 624 _ _ WheelBank293D64.bounds es ids ok
  intro e he s
  rw [same]
  exact known e he s

/-- The two-interval quote applies to the larger physical wheel at the same width. -/
theorem capDivisor (w : WheelDomain) (dvd : SparseTails.p293.wheel.period ∣ w.period)
    (es ids : List (ℕ × ℕ))
    (ok : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read es ids = true) :
    w.CapTable es := by
  have known := cap SparseTails.p293.wheel rfl es ids ok
  intro e he s
  exact (QuotientTable.count_of_divisor dvd s e.1).trans (known e he s)

#print axioms cap
#print axioms capDivisor
end ClosedCusp.SumWheel293
