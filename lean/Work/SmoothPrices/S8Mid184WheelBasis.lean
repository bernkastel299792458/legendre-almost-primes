import Wheel.Shared.P97U2
import Wheel.Shared.P67U2
import LocalRow15Curve1Over1At184To187
import RowWheel
import Wheel.DirectGrid
namespace ClosedCusp.Mid184Direct1852To2302
open LegendreP2.Final LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 H25.WheelDomain H25.WheelTables FutureWheel37Scaled
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
open LocalRow15Curve1Over1At184To187
theorem admiss : row.Admissible := by decide +kernel
theorem degree : row.DegreeOK := LocalRow15Curve1Over1At184To187.degree
def p283 : PrimeTail where
  cutoff := 283
  primes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]
  prime := by decide +kernel
  coprime := by decide +kernel
  positive := by decide +kernel
  factors := by
    have e : FutureWheel37Sieve.modulus (FutureWheel37Sieve.modulus 2310 [13,17,19]) [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283] = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283] : List ℕ).prod := by decide +kernel
    rw [e]; exact factors_of_prime_list _ 283 (by decide +kernel) (by decide +kernel)
end ClosedCusp.Mid184Direct1852To2302
