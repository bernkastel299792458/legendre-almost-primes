import SmoothPrices.S8HybridWheel
namespace K1Next.SmoothPrices.SparseWheel
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelTables
set_option maxHeartbeats 0

/-- Try the cached bounds first and use exact-width recursion only when needed. -/
def affordable (a : Stage) (P : PrimeTail) (q : ℕ×ℕ) : Bool :=
  decide (a.upper q.1≤q.2) || decide ((stage P).upper q.1≤q.2)

theorem eitherCaps {a : Stage} (av : Valid a) (P : PrimeTail) (same : a.modulus=P.wheel.period)
    (qs : List (ℕ×ℕ)) (ok : qs.all (affordable a P)=true) : P.wheel.CapTable qs := by
  intro q h s
  have paid := List.all_eq_true.mp ok q h
  obtain cheap|direct := Bool.or_eq_true_iff.mp paid
  · exact same ▸ ((av q.1 s).1.trans (of_decide_eq_true cheap))
  · have one : [q].all (fun e=>decide ((stage P).upper e.1≤e.2))=true := by simpa using direct
    exact capTable P [q] one q (List.mem_cons_self) s

theorem caps127 (P : PrimeTail) (same : h127.modulus=P.wheel.period) (qs : List (ℕ×ℕ))
    (ok : qs.all (affordable h127 P)=true) : P.wheel.CapTable qs :=
  eitherCaps h127_valid P same qs ok

#print axioms caps127
end K1Next.SmoothPrices.SparseWheel
