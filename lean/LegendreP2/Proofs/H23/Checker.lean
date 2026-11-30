import LegendreP2.Proofs.H23.Sieve
import LegendreP2.Proofs.H23.CellData
import LegendreP2.Proofs.H23.Prefix

/-! S9 §4. A cell uses a checked prime-prefix table at the slab's upper
sieve top. Capacities and the two final prices are compared in ℚ.
The same certificate may be used on several adjacent original cells. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23
noncomputable section

theorem prefix_sound {t : ℕ} {v : Array SieveEntry} (h : PrefixChecked t v) :
    SieveValid t v := by
  induction h with
  | initial => exact sieve_initial
  | advance _ hab hb step ih => exact sieve_advance ih hab hb step

theorem cell_bounds (i : TagIndex) (j : Fin (cellCount i)) (c : CellReceipt)
    (v : Array SieveEntry) (prec : ℕ) (hv : SieveValid c.slab.top v)
    (h : c.Check i v prec) (hcov : c.slab.CoversCell i j) :
    RootCellBound i j ∧ MarkedCellBound i j :=
  cell_bounds_of_lower i j c v prec (sieve_lower hv) h hcov

theorem columns_of_cell_bounds (i : TagIndex)
    (h : ∀ j, RootCellBound i j ∧ MarkedCellBound i j) : RootColumn i ∧ MarkedColumn i :=
  ⟨root_column_of_bounds i fun j => (h j).1, marked_column_of_bounds i fun j => (h j).2⟩

end
end LegendreP2.Proofs.H23
