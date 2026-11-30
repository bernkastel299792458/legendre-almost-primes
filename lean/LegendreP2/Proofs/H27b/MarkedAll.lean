import LegendreP2.Proofs.H27b.MarkedRow0
import LegendreP2.Proofs.H27b.MarkedRow1
import LegendreP2.Proofs.H27b.MarkedRow2
import LegendreP2.Proofs.H27b.MarkedRow3
import LegendreP2.Proofs.H27b.MarkedRow4
import LegendreP2.Proofs.H27b.MarkedRow5
import LegendreP2.Proofs.H27b.MarkedRow6
import LegendreP2.Proofs.H27b.MarkedRow7
import LegendreP2.Proofs.H27b.MarkedRow8

/-! S5 ASSEMBLY §2. The complete marked replay input to G27.s5MarkedPrices. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

theorem markedRows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5MarkedReplay i
  | ⟨0, _⟩ => markedReplay0
  | ⟨1, _⟩ => markedReplay1
  | ⟨2, _⟩ => markedReplay2
  | ⟨3, _⟩ => markedReplay3
  | ⟨4, _⟩ => markedReplay4
  | ⟨5, _⟩ => markedReplay5
  | ⟨6, _⟩ => markedReplay6
  | ⟨7, _⟩ => markedReplay7
  | ⟨8, _⟩ => markedReplay8
  | ⟨k+9, h⟩ => by omega

end LegendreP2.Proofs.H27b
