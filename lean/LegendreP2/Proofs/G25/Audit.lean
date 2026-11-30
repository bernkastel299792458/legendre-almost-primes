import LegendreP2.Proofs.G25.HybridGrant
import LegendreP2.Proofs.G25.LowOuter
import LegendreP2.Proofs.G25.Join
import LegendreP2.Proofs.G25.Bad105
import LegendreP2.Proofs.G25.ColumnDensity
import LegendreP2.Proofs.G25.PhaseJobs
import LegendreP2.Proofs.G25.WheelJobs
import LegendreP2.Proofs.G25.WheelLayers
import LegendreP2.Proofs.G25.AuditWeight
import LegendreP2.Proofs.G25.PriorityCells
import LegendreP2.Proofs.G25.FixedJoin
import LegendreP2.Proofs.G25.OtherPhase
import LegendreP2.Proofs.G25.ColumnSupport
import LegendreP2.Proofs.G25.HybridBoundary

/-! S9 §§2,5–6. Audit the two conditional skeleton signatures, priority
rows, finite checks and actual-window reductions used in the dispatch. -/
#print axioms LegendreP2.Proofs.G25.hybridLowGrant
#print axioms LegendreP2.Proofs.G25.lowOuterReceipts
#print axioms LegendreP2.Proofs.G25.bounds46_50
#print axioms LegendreP2.Proofs.G25.bounds105_108
#print axioms LegendreP2.Proofs.G25.hybridBad_all
#print axioms LegendreP2.Proofs.G25.hybridBad105
#print axioms LegendreP2.Proofs.G25.frozen_check
#print axioms LegendreP2.Proofs.G25.frozen_radius_check
#print axioms LegendreP2.Proofs.G25.frozen_knots
#print axioms LegendreP2.Proofs.G25.rowReceipt
#print axioms LegendreP2.Proofs.G25.positive46
#print axioms LegendreP2.Proofs.G25.priorityCells_checked
#print axioms LegendreP2.Proofs.G25.priorityCells_paid
#print axioms LegendreP2.Proofs.G25.squarePart_price
#print axioms LegendreP2.Proofs.G25.residualPairs_price
#print axioms LegendreP2.Proofs.G25.phaseCellJob_of_prices
#print axioms LegendreP2.Proofs.G25.rowSquareJob_of_prices
#print axioms LegendreP2.Proofs.G25.wheelCountJob_of_shifted
#print axioms LegendreP2.Proofs.G25.quotientMass_le_shifted_wheel
#print axioms LegendreP2.Proofs.G25.quotientMass_le_wheel_layers
#print axioms LegendreP2.Proofs.G25.columnJob_iff_family
#print axioms LegendreP2.Proofs.G25.rootPolynomial_main
#print axioms LegendreP2.Proofs.G25.markedPolynomial_main
#print axioms LegendreP2.Proofs.G25.rootFamily_pointwise
#print axioms LegendreP2.Proofs.G25.markedFamily_pointwise
#print axioms LegendreP2.Proofs.G25.hybridDomain
#print axioms LegendreP2.Proofs.G25.quotientMass_le_wheelNumerator
#print axioms LegendreP2.Proofs.G25.pointwise_finite_credit
#print axioms LegendreP2.Proofs.G25.fixed46Square_paid
#print axioms LegendreP2.Proofs.G25.fixedSquare_gram
#print axioms LegendreP2.Proofs.G25.fixedSquare_pair_zero
#print axioms LegendreP2.Proofs.G25.fixed46Common_of_index
#print axioms LegendreP2.Proofs.G25.squarePhase_le_crude
#print axioms LegendreP2.Proofs.G25.priorityProfile_job
#print axioms LegendreP2.Proofs.G25.rowWheelJob_of_remaining
#print axioms LegendreP2.Proofs.G25.bounds46_50_of_remaining
#print axioms LegendreP2.Proofs.G25.rowReceipt46_of_remaining
#print axioms LegendreP2.Proofs.G25.negativeBound_of_paid
#print axioms LegendreP2.Proofs.G25.phaseErrorJob_grouped
#print axioms LegendreP2.Proofs.G25.rootPolynomial_fee_le_count
#print axioms LegendreP2.Proofs.G25.markedPolynomial_fee_le_count
#print axioms LegendreP2.Proofs.G25.hybridBoundary64
