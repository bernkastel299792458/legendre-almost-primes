import LegendreP2.Proofs.G15.Price
import LegendreP2.Proofs.G15.Euler
import LegendreP2.Proofs.G15.Classes

/-! Acceptance checks for G5, including the type required by SelbergAPI. -/

namespace LegendreP2.Proofs.G15

example : type_of% LegendreP2.Skeleton.signed_moments :=
  LegendreP2.Proofs.G15.signed_moments

end LegendreP2.Proofs.G15

#print axioms LegendreP2.Proofs.G15.signed_moments
#print axioms LegendreP2.Proofs.G15.moment_expansion_le
#print axioms LegendreP2.Proofs.G15.local_fiber
#print axioms LegendreP2.Proofs.G15.local_moment
#print axioms LegendreP2.Proofs.G15.wheel_residue
#print axioms LegendreP2.Proofs.G15.wheel_classes
#print axioms LegendreP2.Proofs.G15.periodic_prefix_bound
#print axioms LegendreP2.Proofs.G15.periodic_prefix_le_excess
#print axioms LegendreP2.Proofs.G15.periodic_prefix_le_mean
#print axioms LegendreP2.Proofs.G15.wheelValue_periodic
#print axioms LegendreP2.Proofs.G15.wheel_prefix_bounds
#print axioms LegendreP2.Proofs.G15.positivePrefix_coprime
#print axioms LegendreP2.Proofs.G15.coprimePrefix_period
#print axioms LegendreP2.Proofs.G15.coprimePrefix_band
#print axioms LegendreP2.Proofs.G15.wheelJumpError_bounds
#print axioms LegendreP2.Proofs.G15.wheelJumpError_oscillation
#print axioms LegendreP2.Proofs.G15.wheelJumpError_extrema
#print axioms LegendreP2.Proofs.G15.wheelValue_dilate
#print axioms LegendreP2.Proofs.G15.wheel_prefix_count
#print axioms LegendreP2.Proofs.G15.wheel_prefix_explicit
#print axioms LegendreP2.Proofs.G15.wheel_class_values
#print axioms LegendreP2.Proofs.G15.signed_moments_price
#print axioms LegendreP2.Proofs.G15.zeroth_moment_euler_one
#print axioms LegendreP2.Proofs.G15.zeroth_moment_euler_wheel
#print axioms LegendreP2.Proofs.G15.first_moment_euler_tail
