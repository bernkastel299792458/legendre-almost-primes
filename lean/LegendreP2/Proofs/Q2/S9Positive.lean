import LegendreP2.Proofs.Q2.Row32Root
import LegendreP2.Proofs.Q2.Row33Root
import LegendreP2.Proofs.Q2.Row35Root
import LegendreP2.Proofs.Q2.Row36Root
import LegendreP2.Proofs.Q2.Row37Root
import LegendreP2.Proofs.Q2.Row32Marked
import LegendreP2.Proofs.Q2.Row33Marked
import LegendreP2.Proofs.Q2.Row35Marked
import LegendreP2.Proofs.Q2.Row36Marked
import LegendreP2.Proofs.Q2.Row37Marked
import LegendreP2.Proofs.H25.FutureHybrid34Root
import LegendreP2.Proofs.H25.FutureHybrid34Marked
import LegendreP2.Assembly.Low

/-! Q2 (S9 §§2,4, skeleton leaf L7). The root and marked columns of all seven
hybrid S9 rows (zero-based rows 31–37, 105 ≤ L ≤ 130), on every closed 1/32
cell, in H25's direct form `HybridCellBound`. Hybrid indices 2 and 6 are
H25A's receipts (FutureHybrid34*/FutureHybrid38*); 0, 1, 3, 4, 5 are new.

With H25's `hybridLowGrant` this gives the skeleton L7 type with no further
hypotheses, and hence `Assembly.LowGrant i` for the seven hybrid rows, i.e. the
`hybrid` field of `Assembly.LowReceipts` that `s9FromReceipts` consumes.

The G25 polynomial form `ColumnJob i c` (the `root`/`marked` fields of
`Assembly.LowRemaining`) is NOT proved here: it asks for an explicit odd
polynomial minorant, which does not follow from these weighted bounds. -/
namespace LegendreP2.Proofs.Q2
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25 LegendreP2.Proofs.H25

theorem s9Root : ∀ (i : Fin 7) (j : Fin (hybridCount i)), HybridCellBound i j .root := by
  intro i
  fin_cases i
  · exact Row32Root.receipt
  · exact Row33Root.receipt
  · exact FutureHybrid34Root.receipt
  · exact Row35Root.receipt
  · exact Row36Root.receipt
  · exact Row37Root.receipt
  · exact FutureHybrid38Root.receipt

theorem s9Marked : ∀ (i : Fin 7) (j : Fin (hybridCount i)), HybridCellBound i j .marked := by
  intro i
  fin_cases i
  · exact Row32Marked.receipt
  · exact Row33Marked.receipt
  · exact FutureHybrid34Marked.receipt
  · exact Row35Marked.receipt
  · exact Row36Marked.receipt
  · exact Row37Marked.receipt
  · exact FutureHybrid38Marked.receipt

/-- The skeleton leaf L7 (`LegendreP2.Skeleton.hybridLowGrant`, stated there
with `sorry`), proved with no extra hypotheses. -/
theorem s9HybridLowGrant : type_of% LegendreP2.Skeleton.hybridLowGrant :=
  H25.hybridLowGrant s9Root s9Marked

/-- Same conclusion as L7 without its three unused inputs (`pe`, `rs`,
`smooth`); the proof is H25's `hybridLowGrant` with the two families supplied. -/
theorem s9HybridGrant (s : LowRow) (hs : s ∈ lowRows)
    (hf : s.method = .hybrid) (n : ℕ) (hn : 1 ≤ n) (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * s.band.grant ≤
      positiveTotal n s.band.delta (s.band.kernel n) - badTotal n s.band.delta (s.band.kernel n) := by
  have h : s ∈ lowRows.filter (fun t => decide (t.method = .hybrid)) :=
    List.mem_filter.mpr ⟨hs, by simp [hf]⟩
  rw [hybridRow_filter] at h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  obtain ⟨j,hj⟩ := hybridCover i n hc
  have rootPay := s9Root i j n hn hc hj
  have markPay := s9Marked i j n hn hc hj
  let r := (hybridRow i).band
  let x := hybridPrices i
  have bad := hybridBad_all lowTableChecks G24.squareSplit_sound G24.wheelCap_sound
    G21.band_geometry verifiedDegree i n hn hc
  have tab := lowTableChecks (hybridRow i) (List.getElem_mem ..)
  have hm := (G21.band_geometry r n hn hc tab.1 (verifiedDegree _ _ tab.2.1)).2.2
  have fit : (r.grant : ℝ) ≤ ((x.rootMain-x.rootFee : ℚ) : ℝ) +
      ((x.markedMain-x.markedFee : ℚ) : ℝ) - x.bad := by
    exact_mod_cast (hybridPrices_checked i).2.2.2.2
  change r.unitMass n * ((x.rootMain-x.rootFee : ℚ) : ℝ) ≤ _ at rootPay
  change r.unitMass n * ((x.markedMain-x.markedFee : ℚ) : ℝ) ≤ _ at markPay
  rw [positiveParts]
  exact (mul_le_mul_of_nonneg_left fit hm.le).trans (by
    rw [mul_sub,mul_add]
    exact sub_le_sub (add_le_add rootPay markPay) bad)

set_option maxRecDepth 8000 in
private theorem hybridMethod : ∀ i : Fin 38, 31 ≤ i.val → (G25.frozenRow i).method = .hybrid := by
  decide +kernel

/-- The positive bound of each hybrid S9 row (zero-based 31–37), in the form
used by `Assembly.LowReceipts.hybrid`; no hypotheses. -/
theorem s9LowGrant (i : Fin 38) (hi : 31 ≤ i.val) : LegendreP2.Assembly.LowGrant i :=
  fun n hn hc => s9HybridGrant (G25.frozenRow i) (List.getElem_mem ..) (hybridMethod i hi) n hn hc

/-- The `hybrid` field of `Assembly.LowReceipts first`, for every seam. -/
theorem s9LowReceiptsHybrid (first : Fin 38) :
    ∀ i : Fin 38, first.val ≤ i.val → 31 ≤ i.val → LegendreP2.Assembly.LowGrant i :=
  fun i _ hi => s9LowGrant i hi

/-- Cross-check: the pe/rs route through the main project's `hybridGrantsOfL7`. -/
example (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 31 ≤ i.val) :
    LegendreP2.Assembly.LowGrant i :=
  LegendreP2.Assembly.hybridGrantsOfL7 s9HybridLowGrant pe i hi

end LegendreP2.Proofs.Q2
