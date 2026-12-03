import S8.RealRows.Dyadic237Plan
import S8.SumWheel293
namespace ClosedCusp.Dyadic237.Wheel
open LegendreP2.Skeleton LegendreP2.Proofs
set_option maxRecDepth 380000
set_option maxHeartbeats 0
namespace B120S2
def caps : List (ℕ × ℕ) := [(14,5)]
def refs : List (ℕ × ℕ) := [(0,624)]
theorem paid : PrimeHeightJob r job120 (job120.block.steps[2]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B120S2
namespace B120S3
def caps : List (ℕ × ℕ) := [(13,5),(14,5)]
def refs : List (ℕ × ℕ) := [(0,624),(0,624)]
theorem paid : PrimeHeightJob r job120 (job120.block.steps[3]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B120S3
namespace B120S4
def caps : List (ℕ × ℕ) := [(13,5)]
def refs : List (ℕ × ℕ) := [(0,624)]
theorem paid : PrimeHeightJob r job120 (job120.block.steps[4]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B120S4
namespace B120S5
def caps : List (ℕ × ℕ) := [(13,5)]
def refs : List (ℕ × ℕ) := [(0,624)]
theorem paid : PrimeHeightJob r job120 (job120.block.steps[5]'(by decide +kernel)) :=
  RowWheel.cap_paid (SumWheel293.cap SparseTails.p293.wheel rfl caps refs (by decide +kernel)) r context.adm context.deg 240 rfl (.slab (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)))) (.slab (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))) (.slab (.slab (.slab .leaf .leaf) (.slab .leaf .leaf)) (.slab (.slab .leaf .leaf) (.slab .leaf .leaf))))) _ _ rfl (by decide +kernel) (by decide +kernel)
end B120S5
#print axioms B120S5.paid
end ClosedCusp.Dyadic237.Wheel
