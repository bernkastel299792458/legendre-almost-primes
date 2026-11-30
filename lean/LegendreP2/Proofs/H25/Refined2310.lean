import LegendreP2.Proofs.H25.LargeWheel
import LegendreP2.Proofs.H25.Payment
import LegendreP2.Proofs.H25.RowAssembly

/-! S9 §5. Apply the existing 2310 translated-count theorem on closed L
subintervals and half-open prime-exponent subintervals. Every leaf keeps the
whole original Abel height. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

inductive WideSplit
  | leaf
  | slab (left right : WideSplit)
  | cut (left right : WideSplit)

def WideSplit.check : WideSplit → BandRow → ℚ → AbelStep → Bool
  | .leaf, r, b, e => decide (1 ≤ 2*r.a+e.lo) && wideTest wheel2310 r b e
  | .slab l h, r, b, e =>
    let m := (r.lo+b)/2
    l.check (restrictWindow r r.lo m) m e && h.check (restrictWindow r m b) b e
  | .cut l h, r, b, e =>
    let m := (e.lo+e.hi)/2
    l.check r b { e with hi := m } && h.check r b { e with lo := m }

theorem WideSplit.sound (t : WideSplit) {r : BandRow} {b : ℚ} {e : AbelStep}
    (hb : r.hi = some b) (ok : t.check r b e = true) (n : ℕ) (hn : 1 ≤ n)
    (hc : r.Contains (logX n)) : singletonPaid r n e := by
  induction t generalizing r b e with
  | leaf =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have pay := wideTest_wheel wheel2310 hb ok.2
    have h := ok.2
    simp only [wideTest,Bool.and_eq_true,decide_eq_true_eq] at h
    exact highWheel_paid h.1.1 h.1.2.1 pay ok.1 n hn hc
  | slab l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    let m := (r.lo+b)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩
    · exact ihr (r := restrictWindow r m b) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 b (by simp [hb])⟩
  | cut l h ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    intro q hp hq
    let m := (e.lo+e.hi)/2
    by_cases hm : (q:ℝ) < r.cut n m
    · exact ihl (e := {e with hi := m}) hb ok.1 hc q (G22.mem_primesLT_iff.mpr
        ⟨(G22.mem_primesLT_iff.mp hp).1,hm⟩) hq
    · exact ihr (e := {e with lo := m}) hb ok.2 hc q hp (le_of_not_gt hm)

def wideSplitAt (i : Fin 38) (j : ℕ) (t : WideSplit) : Bool :=
  match (packedRow i).codes[j]?, (frozenRow i).band.hi with
  | some c, some h => t.check (frozenRow i).band h (rowStep i c)
  | _, _ => false

theorem wideSplitAt_paid (i : Fin 38) (j : ℕ) (t : WideSplit)
    (ok : wideSplitAt i j t = true) : PaidIndex i j := by
  intro c he n hn hc
  unfold wideSplitAt at ok
  cases hh : (frozenRow i).band.hi with
  | none => simp [he,hh] at ok
  | some h => exact t.sound hh (by simpa [he,hh] using ok) n hn hc

end LegendreP2.Proofs.H25
