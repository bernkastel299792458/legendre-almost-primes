import Receipt24Core
import R26Budget
import Caps73u1
import Caps73u4
import Caps73u10
import CapsGroup97
namespace ClearedRow26
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA
open ClearedRow24 hiding heights Entry
open Row26Sharper (heights)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem admissible (j : ℕ) (h : ℚ) (n : ℕ) (hj : j < (packedRow 25).codes.length)
    (hk : ((frozenRow 25).band.kernel n).Valid) :
    ∀ q, InCell (frozenRow 25).band n (ReadOnlyReview.atHeight 25 j h) q →
      ((frozenRow 25).band.kernel n).z ≤ q ∧ (q:ℝ) < ((frozenRow 25).band.kernel n).y := by
  intro q hq
  have hm : (packedRow 25).codes[j]! ∈ (packedRow 25).codes := by simp [getElem!_pos,hj]
  exact cell_outer_domain _ _ n q _ (frozen_check 25) hm hk hq.1 hq.2

private theorem valid (n : ℕ) (hn : 1≤n) (hc : (frozenRow 25).band.Contains (logX n)) :
    ((frozenRow 25).band.kernel n).Valid := by
  have tab := lowTableChecks (frozenRow 25) (List.getElem_mem ..)
  exact (G21.band_geometry _ n hn hc tab.1 (H25.verifiedDegree _ _ tab.2.1)).1

theorem fromSquare (j : ℕ) (h : ℚ) (t : Sq) (hj : j < (packedRow 25).codes.length)
    (height : heights[j]! = h)
    (ok : t.check (frozenRow 25).band 78 (ReadOnlyReview.atHeight 25 j h)=true) :
    Repriced.WindowPrice 25 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 25 j heights[j]!)
  rw [height]
  exact t.sound (by decide +kernel) ok n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))


open WheelTables WheelDomain
abbrev cap67 := ClearedRow24.capSound
theorem cap73 (rs : List Record)
    (c1 : (source .one rs).Sublist Caps73u1.bounds) (c4 : (source .four rs).Sublist Caps73u4.bounds)
    (c10 : (source .ten rs).Sublist Caps73u10.bounds) : p73.wheel.CapTable (rs.map Prod.snd) := by
  intro c h
  obtain ⟨⟨k,p⟩,hp,rfl⟩ := List.mem_map.mp h
  have m : p ∈ source k rs := List.mem_map.mpr ⟨(k,p),List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩
  cases k with
  | one => exact Caps73u1.sound _ (c1.subset m)
  | four => exact Caps73u4.sound _ (c4.subset m)
  | ten => exact Caps73u10.sound _ (c10.subset m)


theorem cap97 (rs : List Record)
    (c1 : (source .one rs).Sublist Caps97u1.bounds) (c4 : (source .four rs).Sublist Caps97u4.bounds)
    (c10 : (source .ten rs).Sublist Caps97u10.bounds) : p97.wheel.CapTable (rs.map Prod.snd) := by
  intro c h
  obtain ⟨⟨k,p⟩,hp,rfl⟩ := List.mem_map.mp h
  have m : p ∈ source k rs := List.mem_map.mpr ⟨(k,p),List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩
  cases k with
  | one => exact Caps97u1.sound _ (c1.subset m)
  | four => exact Caps97u4.sound _ (c4.subset m)
  | ten => exact Caps97u10.sound _ (c10.subset m)


theorem fromWheel67 (j : ℕ) (h : ℚ) (records : List Record) (t : CapTree)
    (hj : j < (packedRow 25).codes.length) (height : heights[j]! = h)
    (caps : p67.wheel.CapTable (records.map Prod.snd))
    (ok : t.check p67.wheel (records.map Prod.snd) (frozenRow 25).band 78 (ReadOnlyReview.atHeight 25 j h) = true) :
    Repriced.WindowPrice 25 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 25 j heights[j]!)
  rw [height]
  exact wheelCount_paid (t.job caps (by decide +kernel) ok) n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))


theorem fromWheel73 (j : ℕ) (h : ℚ) (records : List Record) (t : CapTree)
    (hj : j < (packedRow 25).codes.length) (height : heights[j]! = h)
    (caps : p73.wheel.CapTable (records.map Prod.snd))
    (ok : t.check p73.wheel (records.map Prod.snd) (frozenRow 25).band 78 (ReadOnlyReview.atHeight 25 j h) = true) :
    Repriced.WindowPrice 25 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 25 j heights[j]!)
  rw [height]
  exact wheelCount_paid (t.job caps (by decide +kernel) ok) n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))


theorem fromWheel97 (j : ℕ) (h : ℚ) (records : List Record) (t : CapTree)
    (hj : j < (packedRow 25).codes.length) (height : heights[j]! = h)
    (caps : p97.wheel.CapTable (records.map Prod.snd))
    (ok : t.check p97.wheel (records.map Prod.snd) (frozenRow 25).band 78 (ReadOnlyReview.atHeight 25 j h) = true) :
    Repriced.WindowPrice 25 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 25 j heights[j]!)
  rw [height]
  exact wheelCount_paid (t.job caps (by decide +kernel) ok) n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))


structure Entry where
  j : ℕ
  fee : Repriced.WindowPrice 25 heights j
#print axioms fromSquare
#print axioms fromWheel97
end ClearedRow26
