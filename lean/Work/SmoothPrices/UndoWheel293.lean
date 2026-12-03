import S8.SumWheel293

namespace ClosedCusp.UndoWheel293
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open FutureWheel37Sieve FutureWheel37Scaled QuotientTable K1Next.SmoothPrices.SparseWheel
set_option maxRecDepth 150000
set_option maxHeartbeats 0

/-- A bank for the next prime still bounds the preceding wheel after adding the
    short interval of previously admissible multiples of that prime. -/
def cost (n : ℕ) : ℕ := Base.value Base.top2310 (n/293+1)

theorem interval (w : WheelDomain) (factor : 2310 ∣ w.period)
    (same : 293*w.period = SparseTails.p293.wheel.period)
    (cp : Nat.Coprime 293 w.period) (s n : ℕ) :
    wheelCount w.period s n ≤ wheelCount SparseTails.p293.wheel.period s n + cost n := by
  have z := (buchstab (W:=w.period) (p:=293) (by decide) cp s n).2
  have hn : n ≤ 293*(n/293+1) := by omega
  have hs := ceilq_mono 293 s hn
  rw [ceilq_mul (by decide : 0<293)] at hs
  have hlen : ceilq 293 s n - ceilq 293 s 0 ≤ n/293+1 := by omega
  have x := count_of_divisor factor (ceilq 293 s 0) (n/293+1)
  have y := wc_mono w.period (ceilq 293 s 0) hlen
  rw [z,same]
  exact Nat.add_le_add_left ((y.trans x).trans (Base.bound _ _).1) _

theorem cap (w : WheelDomain) (factor : 2310 ∣ w.period)
    (same : 293*w.period = SparseTails.p293.wheel.period) (cp : Nat.Coprime 293 w.period)
    (es smaller ids : List (ℕ × ℕ))
    (link : es = smaller.map (fun x => (x.1,x.2+cost x.1)))
    (ok : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read smaller ids = true) :
    w.CapTable es := by
  have known := SumWheel293.cap _ rfl smaller ids ok
  intro e he s
  rw [link] at he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  exact (interval w factor same cp s x.1).trans (Nat.add_le_add_right (known x hx s) _)

#print axioms cap
end ClosedCusp.UndoWheel293
