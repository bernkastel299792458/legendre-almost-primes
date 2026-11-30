import LegendreP2.Proofs.H23.Row20
import LegendreP2.Proofs.H23.Row21
import LegendreP2.Proofs.H23.Row22
import LegendreP2.Proofs.H23.Row23
import LegendreP2.Proofs.H23.Row24
import LegendreP2.Proofs.H23.Row25
import LegendreP2.Proofs.H23.Row26
import LegendreP2.Proofs.H23.Row27
import LegendreP2.Proofs.H23.Row28
import LegendreP2.Proofs.H23.Row29
import LegendreP2.Proofs.H23.Row30
import LegendreP2.Proofs.H23.Row31

/-! S9 §4. All tagged rows with lower log endpoint at least 50.
Indices here are the original G23 indices in Fin 31. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Proofs.G23

theorem high_columns (i : TagIndex) (hi : 19 ≤ i.val) :
    RootColumn i ∧ MarkedColumn i := by
  rcases i with ⟨v, hlim⟩
  change 19 ≤ v at hi
  interval_cases v
  · exact row20_columns
  · exact row21_columns
  · exact row22_columns
  · exact row23_columns
  · exact row24_columns
  · exact row25_columns
  · exact row26_columns
  · exact row27_columns
  · exact row28_columns
  · exact row29_columns
  · exact row30_columns
  · exact row31_columns

end LegendreP2.Proofs.H23
