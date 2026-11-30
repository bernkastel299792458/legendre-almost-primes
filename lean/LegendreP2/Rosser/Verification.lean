module

public import LegendreP2.Rosser.Sieve
public import LegendreP2.Rosser.Level

/-!
# Kernel audit for blueprint node R1

These declarations cover the arithmetic weights, prefix property, pointwise
sieve, first-failure formula (including its sign), and exact level bounds in
Manuscript §4.1. The verification script exports their proof closures.
-/

#print axioms LegendreP2.Rosser.supported_prefix
#print axioms LegendreP2.Rosser.boundary_parity
#print axioms LegendreP2.Rosser.boundary_sign
#print axioms LegendreP2.Rosser.squarefree_prime_prod
#print axioms LegendreP2.Rosser.prod_dvd_iff
#print axioms LegendreP2.Rosser.sum_divisors_eq_powerset
#print axioms LegendreP2.Rosser.moebius_prime_prod
#print axioms LegendreP2.Rosser.rosserWeight_prod
#print axioms LegendreP2.Rosser.rosserWeight_values
#print axioms LegendreP2.Rosser.pointwise_sieve
#print axioms LegendreP2.Rosser.boundaryMass_eq_min
#print axioms LegendreP2.Rosser.boundaryMass_nonneg
#print axioms LegendreP2.Rosser.first_failure
#print axioms LegendreP2.Rosser.first_failure_divisors
#print axioms LegendreP2.Rosser.support_level_iff
#print axioms LegendreP2.Rosser.support_level_of_max
#print axioms LegendreP2.Rosser.rosserWeight_ne_zero_lt_of_max
