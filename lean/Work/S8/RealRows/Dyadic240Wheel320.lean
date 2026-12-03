import S8.RealRows.Dyadic240Plan
import S8.SumWheel293
namespace ClosedCusp.Dyadic240.Wheel
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 380000
set_option maxHeartbeats 0
namespace B121S0
def caps : List (ℕ × ℕ) := [(13,5)]
def refs : List (ℕ × ℕ) := [(0,624)]
theorem paid : PrimeHeightJob r job121 (job121.block.steps[0]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 244 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B121S0
#print axioms B121S0.paid
end ClosedCusp.Dyadic240.Wheel
