import SmoothPrices.UndoWheel293

namespace ClosedCusp.UndoWheelList
open LegendreP2.Skeleton LegendreP2.Proofs H25 H25.WheelDomain H25.WheelTables
open FutureWheel37Sieve FutureWheel37Scaled QuotientTable K1Next.SmoothPrices.SparseWheel
set_option maxRecDepth 150000
set_option maxHeartbeats 0

/-- A shift-independent cofactor cap at a small divisor, shared by every removed prime. -/
theorem one {W A p : ℕ} (hp : p.Prime) (cp : p.Coprime W) (dv : A ∣ W)
    (f : ℕ → ℕ) (valid : ∀ t z, wheelCount A t z ≤ f z) (s B : ℕ) :
    wheelCount W s B ≤ wheelCount (p*W) s B + f (B/p+1) := by
  have hn : B ≤ p*(B/p+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have eqn := Nat.div_add_mod B p
    have remn := Nat.mod_lt B hp.pos
    omega
  have hs := ceilq_mono p s hn
  rw [ceilq_mul hp.pos] at hs
  have diff : ceilq p s B-ceilq p s 0 ≤ B/p+1 := by
    exact Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using hs)
  rw [(buchstab hp cp s B).2]
  exact Nat.add_le_add_left (((wc_mono W (ceilq p s 0) diff).trans
    (count_of_divisor dv _ _)).trans (valid _ _)) _

def cost (f : ℕ → ℕ) (ps : List ℕ) (B : ℕ) := (ps.map (fun p=>f (B/p+1))).sum

theorem chain {A : ℕ} (f : ℕ → ℕ) (valid : ∀ t z, wheelCount A t z ≤ f z)
    (ps : List ℕ) (W : ℕ) (factor : A ∣ W) (prime : ∀ p∈ps, p.Prime)
    (coprime : coprimeAll W ps=true) (s B : ℕ) :
    wheelCount W s B ≤ wheelCount (modulus W ps) s B + cost f ps B := by
  induction ps generalizing W with
  | nil => simp [cost,modulus]
  | cons p ps ih =>
    simp only [coprimeAll,Bool.and_eq_true] at coprime
    have hp := prime p List.mem_cons_self
    have step := one hp (Nat.eq_of_beq_eq_true coprime.1) factor f valid s B
    have follow := ih (p*W) (dvd_trans factor (dvd_mul_left W p))
      (fun q hq => prime q (List.mem_cons_of_mem _ hq)) coprime.2
    change wheelCount W s B ≤ wheelCount (modulus (p*W) ps) s B +
      (f (B/p+1) + cost f ps B)
    omega

theorem cap {A : ℕ} (f : ℕ → ℕ) (valid : ∀ t z, wheelCount A t z ≤ f z)
    (ps : List ℕ) (w : WheelDomain) (factor : A ∣ w.period)
    (primes : ∀ p∈ps, p.Prime) (coprime : coprimeAll w.period ps=true)
    (same : modulus w.period ps = SparseTails.p293.wheel.period)
    (es smaller refs : List (ℕ × ℕ))
    (link : es=smaller.map (fun x=>(x.1,x.2+cost f ps x.1)))
    (ok : SumWheelBounds.check 624 WheelBank293D64.widths.read WheelBank293D64.counts.read smaller refs=true) :
    w.CapTable es := by
  have known := SumWheel293.cap _ rfl smaller refs ok
  intro e he s
  rw [link] at he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have bound := chain f valid ps w.period factor primes coprime s x.1
  rw [same] at bound
  exact bound.trans (Nat.add_le_add_right (known x hx s) _)

#print axioms cap
end ClosedCusp.UndoWheelList
