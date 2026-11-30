import LegendreP2.Assembly.Analytic
import LegendreP2.Proofs.G01.N2
import LegendreP2.Proofs.G01.N3
import LegendreP2.Proofs.G02.Numeric
import LegendreP2.Proofs.G02.PrimeBlock
import LegendreP2.Proofs.G23.Domain
import LegendreP2.Proofs.G23.Ratio
import LegendreP2.Proofs.G24.WheelCap
import LegendreP2.Proofs.G24.SquareSplit
import LegendreP2.Proofs.G23.Low
import LegendreP2.Proofs.G24.TagBadCap
import LegendreP2.Proofs.G25.HybridGrant
import LegendreP2.Proofs.G25.LowOuter
import LegendreP2.Proofs.G26.TailPower
import LegendreP2.Proofs.G27.S5Columns
import LegendreP2.Proofs.G27.BadRows
import LegendreP2.Proofs.G27.TightPaidSlab
import LegendreP2.Proofs.G28.Rows

/-! F1 frozen index, 67 leaves in index order. The seven open numerical
leaves are audited with their explicit hypotheses. Also check the independent
assembly theorems reused from F1 and the original finite prefix. -/

#print axioms LegendreP2.Proofs.G03.seam_bounds
#print axioms LegendreP2.Proofs.G01.expLowerSum_sound
#print axioms LegendreP2.Proofs.G01.expBox_sound
#print axioms LegendreP2.Proofs.G01.checkOp_sound
#print axioms LegendreP2.Proofs.G02.primeBitOK_sound
#print axioms LegendreP2.Proofs.G03.finitePrimeChecks
#print axioms LegendreP2.Proofs.G03.endpointTiers
#print axioms LegendreP2.Proofs.G03.productCorrection
#print axioms LegendreP2.Proofs.G03.productEstimates
#print axioms LegendreP2.Proofs.G03.globalPrimeCount
#print axioms LegendreP2.Proofs.G03.halfBoxEstimate
#print axioms LegendreP2.Proofs.G02.directPrefixData
#print axioms LegendreP2.Proofs.G02.primeBlock_sound
#print axioms LegendreP2.Proofs.G06.greaves_pointwise
#print axioms LegendreP2.Proofs.G07.buchstab_diagonal
#print axioms LegendreP2.Proofs.G06.greaves_nonneg
#print axioms LegendreP2.Proofs.G08.hybrid_record
#print axioms LegendreP2.Proofs.G08.hybrid_ratio
#print axioms LegendreP2.Proofs.G09.rosser_pointwise
#print axioms LegendreP2.Proofs.G09.first_failure
#print axioms LegendreP2.Proofs.G10.averaged_boundary
#print axioms LegendreP2.Proofs.G11.envelope_tail
#print axioms LegendreP2.Proofs.G11.tag_support
#print axioms LegendreP2.Proofs.G11.smooth_support_count
#print axioms LegendreP2.Proofs.G12.optimal_square
#print axioms LegendreP2.Proofs.G13.full_gram
#print axioms LegendreP2.Proofs.G13.restricted_gram
#print axioms LegendreP2.Assembly.joint_singleton
#print axioms LegendreP2.Proofs.G14.lcm_group
#print axioms LegendreP2.Proofs.G14.gcd_separate
#print axioms LegendreP2.Proofs.G14.lcm_box_L2
#print axioms LegendreP2.Proofs.G15.signed_moments
#print axioms LegendreP2.Proofs.G16.lattice_smooth
#print axioms LegendreP2.Proofs.G16.phase_block
#print axioms LegendreP2.Proofs.G16.residue_mass
#print axioms LegendreP2.Proofs.G07.bad_square_bound
#print axioms LegendreP2.Proofs.G17.vaalerBound
#print axioms LegendreP2.Proofs.G18.oddPoisson_bound
#print axioms LegendreP2.Proofs.G18.oddStationary_bound
#print axioms LegendreP2.Proofs.G19.spacing_bound
#print axioms LegendreP2.Proofs.G19.weightedSingle_bound
#print axioms LegendreP2.Proofs.G18.oddSingle_bound
#print axioms LegendreP2.Proofs.G20.originalHard_bound
#print axioms LegendreP2.Proofs.G20.hardFourier_bound
#print axioms LegendreP2.Proofs.G20.smoothFourier_bound
#print axioms LegendreP2.Proofs.G24.wheelMask_bound
#print axioms LegendreP2.Proofs.G24.wheelLP_bound
#print axioms LegendreP2.Proofs.G21.band_geometry
#print axioms LegendreP2.Proofs.G22.combineOuter
#print axioms LegendreP2.Proofs.G22.freezeAbel
#print axioms LegendreP2.Proofs.G22.block_of_singletons
#print axioms LegendreP2.Proofs.G22.block_of_signed
#print axioms LegendreP2.Proofs.G22.highKnotSound
#print axioms LegendreP2.Proofs.G23.finiteTagDomain
#print axioms LegendreP2.Proofs.G23.continuousTagRatio
#print axioms LegendreP2.Proofs.G24.wheelCap_sound
#print axioms LegendreP2.Proofs.G24.squareSplit_sound
#print axioms LegendreP2.Proofs.G23.allTagColumns
#print axioms LegendreP2.Proofs.G24.allTagBadCap
#print axioms LegendreP2.Proofs.G25.hybridLowGrant
#print axioms LegendreP2.Proofs.G25.lowOuterReceipts
#print axioms LegendreP2.Proofs.G26.tail_power
#print axioms LegendreP2.Proofs.G27.s5RootPrices
#print axioms LegendreP2.Proofs.G27.s5MarkedPrices
#print axioms LegendreP2.Proofs.G27.s5BadPrices
#print axioms LegendreP2.Proofs.G27.middlePositiveTable
#print axioms LegendreP2.Proofs.G28.registerOuterPlan

#print axioms LegendreP2.Skeleton.window_end
#print axioms LegendreP2.Skeleton.directCheck_sound
#print axioms LegendreP2.Skeleton.score_eq_sum
#print axioms LegendreP2.Skeleton.chainCovers
#print axioms LegendreP2.Skeleton.PositiveReceipt.bound
#print axioms LegendreP2.Skeleton.upperPositiveReceipts
#print axioms LegendreP2.Skeleton.pointwiseOsc
#print axioms LegendreP2.Skeleton.positiveParts
#print axioms LegendreP2.Skeleton.lowGeometryChecks
#print axioms LegendreP2.Skeleton.lowTableChecks
#print axioms LegendreP2.Skeleton.lowChain
#print axioms LegendreP2.Skeleton.upperCoverage
#print axioms LegendreP2.Skeleton.upperRowsChecked
#print axioms LegendreP2.Skeleton.s5PositiveChecks
#print axioms LegendreP2.Proofs.G02.prefixWitness
