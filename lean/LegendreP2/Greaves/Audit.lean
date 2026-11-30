import LegendreP2.Greaves.Expansion
import LegendreP2.Greaves.Coarse
import LegendreP2.Greaves.Window
import LegendreP2.Greaves.Singleton
import LegendreP2.Greaves.Examples

/-! Axiom audit of the Greaves pointwise results and numerical examples. -/
open LegendreP2.Greaves

#print axioms Params.W_pos
#print axioms Params.w_le_W
#print axioms Params.w_le_linear
#print axioms Params.C_nonneg
#print axioms Params.w_nonneg
#print axioms Params.cut_le
#print axioms Params.lt_cut_iff
#print axioms Params.cut_eq_of_lt_Z
#print axioms factor_mass
#print axioms first_two_factors
#print axioms charge_nonneg
#print axioms hcorr_nonpos_of_not_rough
#print axioms hcorr_le
#print axioms hcoarse_le_hcorr
#print axioms hcoarse_le
#print axioms buchstab
#print axioms buchstab_twice
#print axioms hstar_le_hcorr
#print axioms raw_eq_debits
#print axioms mark_exclusive
#print axioms mark_unique
#print axioms charge_le_square
#print axioms hstar_le
#print axioms exists_in_window
#print axioms V7.omega_m
#print axioms V7.frozen_endpoint
#print axioms V7.adjusted_endpoint
#print axioms V7.frozen_counterexample
#print axioms V7.adjusted_check
#print axioms Examples.small_prime
#print axioms Examples.small_cube
#print axioms Examples.small_diagonal
