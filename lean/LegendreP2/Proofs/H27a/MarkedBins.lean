import LegendreP2.Proofs.H27a.MarkedChecker
import LegendreP2.Proofs.H27a.MarkedPrices
import LegendreP2.Proofs.H27a.Abel

/-! S8 and S7 positive marks. Resolve the lookup query once for each selected
ratio. Then check the row's finite list of local geometry and fee records. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

structure MarkKey where
  k : ℕ
  eighths : ℕ
  capNum : ℕ
  lowEighths : ℕ
  rateNum : ℕ
  deriving Inhabited

def MarkKey.receipt (key : MarkKey) (c : PrimeCell) : MarkReceipt :=
  ⟨c,(key.k:ℚ)/256, lookupMarkLoss key.k, (key.eighths:ℚ)/8, (key.capNum:ℚ)/10^9,
    (key.lowEighths:ℚ)/8,(key.rateNum:ℚ)/10^9⟩

def MarkKey.check (x : MarkRow) (k : MarkKey) : Bool :=
  let c := k.receipt ⟨0,0⟩
  decide (850 ≤ k.k ∧ k.k < 1282 ∧ 0 < G27.badExpLower c.g ∧
    1 ≤ c.cap*G27.badExpLower c.g ∧ (10331/100000)*supportCost x.top c.supportLo 4 ≤ c.rate)

theorem MarkKey.fees {x : MarkRow} {k : MarkKey} (ck : k.check x = true) (c : PrimeCell) :
    (k.receipt c).Fees x := by
  obtain ⟨ha,hb,e,i,cost⟩ := of_decide_eq_true ck
  exact ⟨lookupMarkLoss_sound k.k ⟨ha,hb⟩,e,i,cost⟩

structure MarkBin where
  cell : PrimeCell
  slot : ℕ

def MarkScan (r : BandRow) (x : MarkRow) (keys : Array MarkKey) (a : ℚ) : List MarkBin → Bool
  | [] => true
  | c :: cs => decide (c.slot < keys.size ∧ ((keys[c.slot]!).receipt c.cell).Check r x a) &&
      MarkScan r x keys c.cell.hi cs

theorem markedBins (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    {r : BandRow} {x : MarkRow} (hr : x.Check r) {keys : Array MarkKey}
    (hkeys : ∀ i : Fin keys.size, (keys[i.val]).check x = true) {a : ℚ} {bs : List MarkBin}
    (scan : MarkScan r x keys a bs = true) : OnRow r (fun n => AxisLower r n a (bs.map MarkBin.cell)) := by
  induction bs generalizing a with
  | nil => exact fun _ _ _ => True.intro
  | cons c cs ih =>
    obtain ⟨⟨hs,ck⟩,next⟩ := (show (c.slot < keys.size ∧ ((keys[c.slot]!).receipt c.cell).Check r x a) ∧
      MarkScan r x keys c.cell.hi cs=true by simpa [MarkScan] using scan)
    have fees : ((keys[c.slot]!).receipt c.cell).Fees x := by
      apply MarkKey.fees
      simpa only [getElem!_pos keys c.slot hs] using hkeys ⟨c.slot,hs⟩
    intro n hn hc
    exact ⟨fun p hp => markCell_sound pe rs sq r x _ a hr fees ck n hn hc p hp, ih next n hn hc⟩

end LegendreP2.Proofs.H27a
