import Solution
import Main
import SmoothedCutoff

theorem SchoenfeldRoute.reciprocal_smoothed_tail :
    ∀ x : ℝ, 4000000000 ≤ x → LegendreInputs.reciprocalBound (1/5) x :=
  SchoenfeldRoute.reciprocal_smoothed riemannHypothesis
    (schoenfeld_strict_bound_iff_riemannHypothesis.mpr riemannHypothesis)

example (c x : ℝ) : LegendreInputs.reciprocalBound c x ↔
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) -
      (Real.log (Real.log x) + LegendreInputs.mertensConstant)| ≤ c / (Real.log x)^3 :=
  Iff.rfl

#print axioms riemannHypothesis
#print axioms schoenfeld_strict_bound_iff_riemannHypothesis
#print axioms LegendreInputs.reciprocalBound
#print axioms SchoenfeldRoute.reciprocal_smoothed_tail
