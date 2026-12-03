import SmoothPrices.UndoWheelList
import Wheel.Shared.P97U2
namespace ClosedCusp.SmallWheel97
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open FutureWheel37Sieve FutureWheel37Scaled QuotientTable
def value (n : ℕ) := min (Base.value Base.top2310 n) (SharedP97U2.raw ((n+1)/2))
theorem sound (s n : ℕ) : wheelCount p97.wheel.period s n ≤ value n := by
  apply le_min
  · exact (count_of_divisor (by decide +kernel : 2310 ∣ p97.wheel.period) s n).trans (Base.bound s n).1
  · have len : n≤2*((n+1)/2) := by omega
    exact (wc_mono p97.wheel.period s len).trans
      (SharedBounds.rawBound ShelfU2.registered19 ShelfU2.registered97 _ s)
#print axioms sound
end ClosedCusp.SmallWheel97
