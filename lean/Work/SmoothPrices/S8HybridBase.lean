import SmoothPrices.S8SparseWheel
import Wheel.Shelves.U2To193
namespace K1Next.SmoothPrices.SparseWheel
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables H25.FutureWheel37Sieve QuotientTable

def useEven (a : Stage) (b : Bounds) : Stage :=
  ⟨a.modulus,
   fun n=>if (n+1)/2<b.size then b.hi ((n+1)/2) else a.upper n,
   fun n=>if n/2<b.size then b.lo (n/2) else a.lower n⟩

theorem useEven_valid {a : Stage} {b : Bounds} (va : Valid a) (vb : b.Valid 2 a.modulus) :
    Valid (useEven a b) := by
  intro n s
  constructor
  · change wheelCount a.modulus s n ≤ (if _ then _ else _)
    split
    · rename_i h
      exact (wc_mono a.modulus s (by omega : n≤2*((n+1)/2))).trans (vb.1 _ h s)
    · exact (va n s).1
  · change (if _ then _ else _) ≤ wheelCount a.modulus s n
    split
    · exact (vb.2 _ s).trans (wc_mono a.modulus s (by omega : 2*(n/2)≤n))
    · exact (va n s).2

theorem capsFromStage {a : Stage} (v : Valid a) (P : PrimeTail) (same : a.modulus=P.wheel.period)
    (qs : List (ℕ×ℕ)) (ok : qs.all (fun q=>decide (a.upper q.1≤q.2))=true) : P.wheel.CapTable qs := by
  intro q h s
  exact same ▸ ((v q.1 s).1.trans (of_decide_eq_true (List.all_eq_true.mp ok q h)))

#print axioms useEven_valid
end K1Next.SmoothPrices.SparseWheel
