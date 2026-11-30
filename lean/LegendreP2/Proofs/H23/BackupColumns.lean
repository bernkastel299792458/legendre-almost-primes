import LegendreP2.Proofs.H23.Row14
import LegendreP2.Proofs.H23.Row15
import LegendreP2.Proofs.H23.Row16

/-! S9 §4. Both frozen columns of the three backup rows on [32,40]. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

theorem backup_columns (i : TagIndex) (hlo : 13 ≤ i.val) (hhi : i.val ≤ 15) :
    RootColumn i ∧ MarkedColumn i := by
  rcases i with ⟨v, hv⟩
  change 13 ≤ v at hlo
  change v ≤ 15 at hhi
  interval_cases v
  · exact row14_columns
  · exact row15_columns
  · exact row16_columns

end LegendreP2.Proofs.H23
