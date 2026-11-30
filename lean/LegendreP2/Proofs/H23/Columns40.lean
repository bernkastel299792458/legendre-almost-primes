import LegendreP2.Proofs.H23.Row17
import LegendreP2.Proofs.H23.Row18
import LegendreP2.Proofs.H23.High
import LegendreP2.Proofs.H23.LogBands
import LegendreP2.Proofs.G23.Low
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b

/-! S9 §4. Both columns on the closed log interval [40,105], assembling
R17–R18, the G23 tight row, and the H23 high rows. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23

/-- The two new rows in the original zero-based G23 indexing. -/
theorem columns_17_18 (i : TagIndex) (hlo : 16 ≤ i.val) (hhi : i.val ≤ 17) :
    RootColumn i ∧ MarkedColumn i := by
  rcases i with ⟨v, hv⟩
  change 16 ≤ v at hlo
  change v ≤ 17 at hhi
  interval_cases v
  · exact row17_columns
  · exact row18_columns

/-- Both G23 columns on each row starting at or above 40. -/
theorem columns_from_40 (i : TagIndex) (hi : 16 ≤ i.val) :
    RootColumn i ∧ MarkedColumn i := by
  by_cases hhigh : 19 ≤ i.val
  · exact high_columns i hhigh
  by_cases hmiddle : i.val ≤ 17
  · exact columns_17_18 i hi hmiddle
  have htight : i = 18 := Fin.ext (show i.val = 18 by omega)
  subst i
  exact tight_columns G16.residue_mass G16.lattice_smooth

/-- A single original row contains the window and pays both of its frozen quotes. -/
theorem window_columns_40_105 (n : ℕ) (hn : 1 ≤ n)
    (hlo : 40 ≤ logX n) (hhi : logX n ≤ 105) :
    ∃ i : TagIndex, 16 ≤ i.val ∧ (tagRow i).band.Contains (logX n) ∧
      (tagRow i).band.unitMass n * rootQuote (tagRow i) ≤
        weightedTotal n (tagRow i).band.delta (rootPart ((tagRow i).band.kernel n)) ∧
      (tagRow i).band.unitMass n * markedQuote (tagRow i) ≤
        weightedTotal n (tagRow i).band.delta (markedPart ((tagRow i).band.kernel n)) := by
  obtain ⟨i, hi, hc⟩ := exists_tagRow_40_105 (logX n) hlo hhi
  obtain ⟨root, marked⟩ := columns_from_40 i hi
  exact ⟨i, hi, hc, root n hn hc, marked n hn hc⟩

end LegendreP2.Proofs.H23
