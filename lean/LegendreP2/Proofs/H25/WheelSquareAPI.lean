import LegendreP2.Proofs.H25.WheelSquareSingleton
import LegendreP2.Proofs.G07.SieveSquare
import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G14.LcmGroup
import LegendreP2.Proofs.G14.GcdSeparate
import LegendreP2.Proofs.G14.LcmBox
import LegendreP2.Proofs.G15.Moments
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b
import LegendreP2.Proofs.G16.F2c

/-! S9 §5. Supply the Selberg API from the proved G07, G12–G16 leaves
and the H25 proof of the two exclusive quotient events. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton

theorem squareAPI : SelbergAPI :=
  ⟨G12.optimal_square, G13.full_gram, G13.restricted_gram, squareSingleton,
    G14.lcm_group, G14.gcd_separate, G14.lcm_box_L2, G15.signed_moments,
    G16.lattice_smooth, G16.phase_block, G16.residue_mass, G07.bad_square_bound⟩

end LegendreP2.Proofs.H25