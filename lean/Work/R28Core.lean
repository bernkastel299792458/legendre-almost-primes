import Receipt24Core
import R28Budget
namespace ClearedRow28
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25
open LegendreP2.Proofs.H25 LegendreP2.Proofs.K2.PhaseSquareA
open ClearedRow24 hiding heights Entry
open Row28Sharper (heights)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option Elab.async false
private theorem admissible (j : ℕ) (h : ℚ) (n : ℕ) (hj : j < (packedRow 27).codes.length)
    (hk : ((frozenRow 27).band.kernel n).Valid) :
    ∀ q, InCell (frozenRow 27).band n (ReadOnlyReview.atHeight 27 j h) q →
      ((frozenRow 27).band.kernel n).z ≤ q ∧ (q:ℝ) < ((frozenRow 27).band.kernel n).y := by
  intro q hq
  have hm : (packedRow 27).codes[j]! ∈ (packedRow 27).codes := by simp [getElem!_pos,hj]
  exact cell_outer_domain _ _ n q _ (frozen_check 27) hm hk hq.1 hq.2

private theorem valid (n : ℕ) (hn : 1≤n) (hc : (frozenRow 27).band.Contains (logX n)) :
    ((frozenRow 27).band.kernel n).Valid := by
  have tab := lowTableChecks (frozenRow 27) (List.getElem_mem ..)
  exact (G21.band_geometry _ n hn hc tab.1 (H25.verifiedDegree _ _ tab.2.1)).1

theorem fromSquare (j : ℕ) (h : ℚ) (t : Sq) (hj : j < (packedRow 27).codes.length)
    (height : heights[j]! = h)
    (ok : t.check (frozenRow 27).band 88 (ReadOnlyReview.atHeight 27 j h)=true) :
    Repriced.WindowPrice 27 heights j := by
  intro n hn hc
  change singletonPaid _ _ (ReadOnlyReview.atHeight 27 j heights[j]!)
  rw [height]
  exact t.sound (by decide +kernel) ok n hn hc (valid n hn hc) (admissible j h n hj (valid n hn hc))


open WheelTables WheelDomain
abbrev cap67 := ClearedRow24.capSound
structure Entry where
  j : ℕ
  fee : Repriced.WindowPrice 27 heights j
#print axioms fromSquare
end ClearedRow28
