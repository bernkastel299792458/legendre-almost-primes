import Receipt24Data
import ReadOnlyBridge
import LinearTree
import Caps67u1
import Caps67u4
import Caps67u10

namespace ClearedRow24
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false

inductive Sq where
  | primary (v : ResidualQuote)
  | linear (v : ResidualQuote)
  | split (l h : Sq)

def Sq.check : Sq → BandRow → ℚ → AbelStep → Bool
  | .primary v, r, hi, e => K4.PhaseSquareK4.leafCheck4 v r hi e
  | .linear v, r, hi, e => S9LinearCheck.leafCheck4 v r hi e
  | .split l h, r, hi, e =>
    let m := (r.lo+hi)/2
    l.check (restrictWindow r r.lo m) m e && h.check (restrictWindow r m hi) hi e

theorem Sq.sound (t : Sq) {r : BandRow} {e : AbelStep} {hi : ℚ}
    (hh : r.hi=some hi) (ok : t.check r hi e=true) (n : ℕ) (hn : 1≤n)
    (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, InCell r n e q → (r.kernel n).z≤q ∧ (q:ℝ)<(r.kernel n).y) :
    singletonPaid r n e := by
  induction t generalizing r hi with
  | primary v => exact K4.PhaseSquareK4.leafSound4 v hh ok n hn hc hk domain
  | linear v => exact S9LinearCheck.leafSound v hh ok n hn hc hk domain
  | split l h ihl ihr =>
    simp only [Sq.check,Bool.and_eq_true] at ok
    let m := (r.lo+hi)/2
    by_cases hm : logX n ≤ (m:ℝ)
    · exact ihl (r := restrictWindow r r.lo m) rfl ok.1
        ⟨hc.1,by simpa [restrictWindow] using hm⟩ hk domain
    · exact ihr (r := restrictWindow r m hi) rfl ok.2
        ⟨le_of_not_ge hm,by simpa [restrictWindow] using hc.2 hi (by simp [hh])⟩ hk domain

private theorem admissible (j : ℕ) (h : ℚ) (n : ℕ) (hj : j < (packedRow 23).codes.length)
    (hk : ((frozenRow 23).band.kernel n).Valid) :
    ∀ q, InCell (frozenRow 23).band n (ReadOnlyReview.atHeight 23 j h) q →
      ((frozenRow 23).band.kernel n).z ≤ q ∧ (q:ℝ) < ((frozenRow 23).band.kernel n).y := by
  intro q hq
  have hm : (packedRow 23).codes[j]! ∈ (packedRow 23).codes := by simp [getElem!_pos,hj]
  exact cell_outer_domain _ _ n q _ (frozen_check 23) hm hk hq.1 hq.2

private theorem valid (n : ℕ) (hn : 1≤n) (hc : (frozenRow 23).band.Contains (logX n)) :
    ((frozenRow 23).band.kernel n).Valid := by
  have tab := lowTableChecks (frozenRow 23) (List.getElem_mem ..)
  exact (G21.band_geometry _ n hn hc tab.1 (H25.verifiedDegree _ _ tab.2.1)).1

theorem fromSquare (j : ℕ) (h : ℚ) (t : Sq) (hj : j < (packedRow 23).codes.length)
    (height : heights[j]! = h)
    (ok : t.check (frozenRow 23).band 70 (ReadOnlyReview.atHeight 23 j h)=true) :
    Repriced.WindowPrice 23 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 23 j heights[j]!)
  rw [height]
  exact t.sound (by decide +kernel) ok n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))

open WheelTables WheelDomain
inductive Table where
  | one
  | four
  | ten
  deriving DecidableEq
abbrev Record := Table × (ℕ × ℕ)
def source (k : Table) (rs : List Record) : List (ℕ × ℕ) := (rs.filter (fun v => decide (v.1=k))).map Prod.snd

theorem capSound (rs : List Record)
    (c1 : (source .one rs).Sublist Caps67u1.bounds) (c4 : (source .four rs).Sublist Caps67u4.bounds)
    (c10 : (source .ten rs).Sublist Caps67u10.bounds) : p67.wheel.CapTable (rs.map Prod.snd) := by
  intro c h
  obtain ⟨⟨k,p⟩,hp,rfl⟩ := List.mem_map.mp h
  have m : p ∈ source k rs := List.mem_map.mpr ⟨(k,p),List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩
  cases k with
  | one => exact Caps67u1.sound _ (c1.subset m)
  | four => exact Caps67u4.sound _ (c4.subset m)
  | ten => exact Caps67u10.sound _ (c10.subset m)

theorem fromWheel (j : ℕ) (h : ℚ) (records : List Record) (t : CapTree)
    (hj : j < (packedRow 23).codes.length) (height : heights[j]! = h)
    (caps : p67.wheel.CapTable (records.map Prod.snd))
    (ok : t.check p67.wheel (records.map Prod.snd) (frozenRow 23).band 70 (ReadOnlyReview.atHeight 23 j h) = true) :
    Repriced.WindowPrice 23 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 23 j heights[j]!)
  rw [height]
  exact wheelCount_paid (t.job caps (by decide +kernel) ok) n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))

structure Entry where
  j : ℕ
  fee : Repriced.WindowPrice 23 heights j

#print axioms fromSquare
#print axioms fromWheel
end ClearedRow24
