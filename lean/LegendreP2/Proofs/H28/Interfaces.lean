import LegendreP2.Proofs.H28.Singleton
import LegendreP2.Proofs.G07.SieveSquare
import LegendreP2.Proofs.G08.P4a
import LegendreP2.Proofs.G08.P4b
import LegendreP2.Proofs.G09.Pointwise
import LegendreP2.Proofs.G09.FirstFailure
import LegendreP2.Proofs.G10.AveragedBoundary
import LegendreP2.Proofs.G11.SmoothSupportCount
import LegendreP2.Proofs.G11.TagSupport
import LegendreP2.Proofs.G11.Layer64
import LegendreP2.Proofs.G13.FullGram
import LegendreP2.Proofs.G13.G2b
import LegendreP2.Proofs.G14.GcdSeparate
import LegendreP2.Proofs.G14.LcmGroup
import LegendreP2.Proofs.G14.LcmBox
import LegendreP2.Proofs.G15.Moments
import LegendreP2.Proofs.G16.F2a
import LegendreP2.Proofs.G16.F2b
import LegendreP2.Proofs.G16.F2c
import LegendreP2.Proofs.G17.B1
import LegendreP2.Proofs.G18.B2Full
import LegendreP2.Proofs.G18.B3a
import LegendreP2.Proofs.G18.B4b
import LegendreP2.Proofs.G19.Weighted
import LegendreP2.Proofs.G19.Spacing
import LegendreP2.Proofs.G20.HardFourier
import LegendreP2.Proofs.G20.OriginalHard
import LegendreP2.Proofs.G20.SmoothFourier

/-! U2t. Assemble the three mathematical interfaces used by the high
negative price and oscillation proofs from their proved project leaves. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton

theorem rosser : RosserAPI :=
  ⟨G08.hybrid_record, G08.hybrid_ratio, G09.rosser_pointwise, G09.first_failure,
   G10.averaged_boundary, G11.envelope_tail, G11.tag_support, G11.smooth_support_count⟩

theorem selberg : SelbergAPI :=
  ⟨G12.optimal_square, G13.full_gram, G13.restricted_gram, singleton,
    G14.lcm_group, G14.gcd_separate, G14.lcm_box_L2, G15.signed_moments,
    G16.lattice_smooth, G16.phase_block, G16.residue_mass, G07.bad_square_bound⟩

theorem fourier : FourierAPI :=
  ⟨G19.weightedSingle_bound G19.spacing_bound,
   G18.oddSingle_bound G18.oddPoisson_bound G18.oddStationary_bound,
   G20.hardFourier_bound G17.vaalerBound, G20.originalHard_bound G17.vaalerBound,
   G20.smoothFourier_bound⟩

#print axioms rosser
#print axioms selberg
#print axioms fourier
end LegendreP2.Proofs.H28
