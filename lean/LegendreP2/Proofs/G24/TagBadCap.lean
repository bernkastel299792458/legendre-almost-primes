import LegendreP2.Proofs.G24.TagAssembly
import LegendreP2.Proofs.G24.SmallPayments
import LegendreP2.Proofs.G24.FinitePayments

/-! S9 PROOF §§5–6. L6, the frozen bad-square debit of every all-tag row.
The closed rational certificate uses the selected square cutoff on each cell.
The fifteen finite rows use a reciprocal-square upper bound after 16384. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton

theorem allTagBadCap (split : type_of% squareSplit_sound)
    (s : LowRow) (hs : s ∈ lowRows) (sm : Bool) (x y b : ℚ)
    (hf : s.method = .allTags sm x y b) (n : ℕ) (hn : 1 ≤ n)
    (hc : s.band.Contains (logX n)) :
    badTotal n s.band.delta (s.band.kernel n) ≤ s.band.unitMass n * b := by
  exact allTagBadCap_of_payments split (tagPayments_of_parts smallPayments_checked finitePayments_checked)
    s hs sm x y b hf n hn hc

end LegendreP2.Proofs.G24
