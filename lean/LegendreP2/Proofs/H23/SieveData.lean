import Mathlib.Data.Nat.Log

/-! S9 §4. Fixed-point checkpoints for a dyadic capacity sieve. Initial
errors use the smooth F2b bound at δ ≥ 1/5. -/

namespace LegendreP2.Proofs.H23

structure SieveEntry where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Inhabited, Repr

abbrev sieveScale : ℕ := 1000000000000

def sieveInit : Array SieveEntry := Array.ofFn fun (k : Fin 85) =>
  let e := min (sieveScale * 32 / (2^k.val)) (sieveScale * 1024 / (2^(2*k.val))) + 1
  ⟨sieveScale - e, sieveScale + e⟩

def sieveShift (p : ℕ) := (p-1).log2 + 1

def sieveEntryStep (v : Array SieveEntry) (p k : ℕ) : SieveEntry :=
  let z := v[k]!
  let s := sieveShift p
  if s ≤ k then
    let w := v[k-s]!
    ⟨z.lo - (w.hi/p + 1), z.hi - w.lo/p⟩
  else ⟨0, z.hi⟩

def sieveStep (v : Array SieveEntry) (p : ℕ) : Array SieveEntry :=
  Array.ofFn fun (k : Fin 85) => sieveEntryStep v p k.val

end LegendreP2.Proofs.H23
