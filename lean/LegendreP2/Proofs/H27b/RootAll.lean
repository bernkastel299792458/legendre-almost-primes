import LegendreP2.Proofs.H27b.RootRow0
import LegendreP2.Proofs.H27b.RootRow1
import LegendreP2.Proofs.H27b.RootRow2
import LegendreP2.Proofs.H27b.RootRow3
import LegendreP2.Proofs.H27b.RootRow4
import LegendreP2.Proofs.H27b.RootRow5
import LegendreP2.Proofs.H27b.RootRow6
import LegendreP2.Proofs.H27b.RootRow7
import LegendreP2.Proofs.H27b.TailRow

/-! S5 ASSEMBLY §2. The nine root row proofs in G27 dispatch order. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Proofs.G27 LegendreP2.Skeleton

theorem rootRows : ∀ i, LegendreInputs.PrimeEstimates → RosserAPI → FourierAPI → TailControl → S5RootReplay i
  | ⟨0,_⟩ => rootReplay0
  | ⟨1,_⟩ => rootReplay1
  | ⟨2,_⟩ => rootReplay2
  | ⟨3,_⟩ => rootReplay3
  | ⟨4,_⟩ => rootReplay4
  | ⟨5,_⟩ => rootReplay5
  | ⟨6,_⟩ => rootReplay6
  | ⟨7,_⟩ => rootReplay7
  | ⟨8,_⟩ => rootReplay8
  | ⟨k+9,h⟩ => by omega

end LegendreP2.Proofs.H27b
