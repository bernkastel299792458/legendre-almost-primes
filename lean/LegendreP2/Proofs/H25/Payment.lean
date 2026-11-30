import LegendreP2.Proofs.G25.WheelRange
import LegendreP2.Proofs.G22.L8

/-! S9 §5, L9. Subdivide the true log window and half-open prime cell
independently. Every leaf uses the original height and a rational wheel test.
Consequently the subdivisions introduce no knots and no Abel variation fee. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

inductive PaymentTree
  | short
  | profile
  | slab (left right : PaymentTree)
  | cut (left right : PaymentTree)
  deriving Repr

def restrictWindow (r : BandRow) (a b : ℚ) : BandRow := { r with lo := a, hi := some b }

/-- The tree splits at exact midpoints. A cut of the prime axis preserves the
frozen height on both sides. Only the outermost endpoints enter the ledger. -/
def PaymentTree.check : PaymentTree → BandRow → ℚ → AbelStep → Bool
  | .short, r, b, e => shortCheck r b e
  | .profile, r, b, e => decide (1 ≤ 2*r.a + e.lo) && profileTest r b e
  | .slab l h, r, b, e =>
      let m := (r.lo+b)/2
      l.check (restrictWindow r r.lo m) m e && h.check (restrictWindow r m b) b e
  | .cut l h, r, b, e =>
      let m := (e.lo+e.hi)/2
      l.check r b { e with hi := m } && h.check r b { e with lo := m }

theorem PaymentTree.sound (t : PaymentTree) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e := by
  induction t generalizing r b e with
  | short => exact shortCheck_paid r b e hb ok n hn hc
  | profile =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨hm, ht⟩ := ok
    exact profileTest_paid hb ht (of_decide_eq_true hm) n hn hc
  | slab l h ihl ihr =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨hl, hh⟩ := ok
    let m := (r.lo+b)/2
    by_cases hm : logX n ≤ (m : ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl hl ⟨hc.1, by simpa [restrictWindow] using hm⟩
    · exact ihr (r := restrictWindow r m b) rfl hh
        ⟨le_of_not_ge hm, by simpa [restrictWindow] using hc.2 b (by simp [hb])⟩
  | cut l h ihl ihr =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨hl, hh⟩ := ok
    intro q hp hq
    let m := (e.lo+e.hi)/2
    by_cases hm : (q : ℝ) < r.cut n m
    · exact ihl (e := { e with hi := m }) hb hl hc q (G22.mem_primesLT_iff.mpr
        ⟨(G22.mem_primesLT_iff.mp hp).1, hm⟩) hq
    · exact ihr (e := { e with lo := m }) hb hh hc q hp (le_of_not_gt hm)

def indexedPayment (i : Fin 38) (j : ℕ) (t : PaymentTree) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c, some b => t.check (frozenRow i).band b (rowStep i c)
  | _, _ => false

theorem indexedPayment_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow i).band.Contains (logX n) →
        singletonPaid (frozenRow i).band n (rowStep i c) := by
  unfold indexedPayment at ok
  cases hj : (packedRow i).codes[j]? with
  | none => simp [hj] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [hj, hb] at ok
    | some b =>
      exact ⟨c, rfl, t.sound hb (by simpa [hj, hb] using ok)⟩

end LegendreP2.Proofs.H25
