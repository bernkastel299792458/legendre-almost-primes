import RowWheel

namespace ClosedCusp.PhysicalCap
open LegendreP2.Skeleton LegendreP2.Proofs H25

theorem append {w : WheelDomain} {a b : List (ℕ×ℕ)}
    (left : w.CapTable a) (right : w.CapTable b) : w.CapTable (a++b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact left e h
  · exact right e h

#print axioms append
end ClosedCusp.PhysicalCap
