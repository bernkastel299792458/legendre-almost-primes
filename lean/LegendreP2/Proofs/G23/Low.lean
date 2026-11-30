import LegendreP2.Proofs.G23.Columns
import LegendreP2.Proofs.G23.TightRootRow
import LegendreP2.Proofs.G23.TightMarked
import LegendreP2.Proofs.G23.TagBoundary

/-! G23, L5. Use the completed direct sieve on the tight row, the zero
lower tree on the first six marked columns, and separately checkable
certificates on the other cells. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton
noncomputable section

theorem tight_columns (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth) :
    RootColumn 18 ∧ MarkedColumn 18 :=
  ⟨row19_root residue smooth, tightMarked residue smooth⟩

/-- The sixteen quarter-slab proofs discharge both prices on every finer dispatch cell. -/
theorem tight_cell_bounds (residue : type_of% residue_mass) (smooth : type_of% lattice_smooth)
    (j : Fin (cellCount 18)) : RootCellBound 18 j ∧ MarkedCellBound 18 j := by
  obtain ⟨root,marked⟩ := tight_columns residue smooth
  exact ⟨fun n hn hc _ => root n hn hc, fun n hn hc _ => marked n hn hc⟩

set_option maxRecDepth 8000 in
theorem marked_zero_iff : ∀ i : TagIndex, markedQuote (tagRow i) = 0 ↔ i.val < 6 := by
  decide +kernel

theorem allTagColumns_of_cell_bounds
    (residue : type_of% residue_mass)
    (rootBounds : ∀ i : TagIndex, i ≠ 18 → ∀ j, RootCellBound i j)
    (markedBounds : ∀ i : TagIndex, 6 ≤ i.val → i ≠ 18 → ∀ j, MarkedCellBound i j)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (dom : type_of% Skeleton.finiteTagDomain) (ratio : type_of% Skeleton.continuousTagRatio)
    (smooth : type_of% lattice_smooth)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * x ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n)) ∧
    s.band.unitMass n * y ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n)) := by
  apply assemble_columns _ _ s hs sm x y b hf n hn hc
  · intro i
    apply root_column_of_bounds
    intro j
    by_cases ht : i = 18
    · subst i
      exact (tight_cell_bounds residue smooth j).1
    · exact rootBounds i ht j
  · intro i
    apply marked_column_of_bounds
    intro j
    by_cases ht : i = 18
    · subst i
      exact (tight_cell_bounds residue smooth j).2
    · by_cases hz : i.val < 6
      · exact fun n hn hc _ => zero_marked_column i ((marked_zero_iff i).mpr hz) n hn hc
      · exact markedBounds i (by omega) ht j

/-- The V8 main and fee certificates are sufficient on every remaining cell. -/
theorem allTagColumns
    (residue : type_of% residue_mass)
    (rootCells : ∀ i : TagIndex, i ≠ 18 → ∀ j, RootCell i j)
    (markedCells : ∀ i : TagIndex, 6 ≤ i.val → i ≠ 18 → ∀ j, MarkedCell i j)
    (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (dom : type_of% Skeleton.finiteTagDomain) (ratio : type_of% Skeleton.continuousTagRatio)
    (smooth : type_of% lattice_smooth)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    s.band.unitMass n * x ≤ weightedTotal n s.band.delta (rootPart (s.band.kernel n)) ∧
    s.band.unitMass n * y ≤ weightedTotal n s.band.delta (markedPart (s.band.kernel n)) := by
  exact allTagColumns_of_cell_bounds residue
    (fun i hi j => root_bound_of_certificate residue smooth i j (rootCells i hi j))
    (fun i hnz hi j => marked_bound_of_certificate residue smooth i j (markedCells i hnz hi j))
    pe rs dom ratio smooth s hs sm x y b hf n hn hc

end
end LegendreP2.Proofs.G23
