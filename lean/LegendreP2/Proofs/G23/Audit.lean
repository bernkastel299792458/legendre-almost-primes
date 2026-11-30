import LegendreP2.Proofs.G23.Low

/-! G23 signature comparisons and transitive axiom audit of the delivered theorems. -/
namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton

example : type_of% Skeleton.finiteTagDomain := LegendreP2.Proofs.G23.finiteTagDomain
example : type_of% Skeleton.continuousTagRatio := LegendreP2.Proofs.G23.continuousTagRatio
example (residue : type_of% residue_mass)
    (roots : ∀ i : TagIndex, i ≠ 18 → ∀ j, RootCell i j)
    (marks : ∀ i : TagIndex, 6 ≤ i.val → i ≠ 18 → ∀ j, MarkedCell i j) :
    type_of% Skeleton.allTagColumns := LegendreP2.Proofs.G23.allTagColumns residue roots marks

#print axioms LegendreP2.Proofs.G23.allTagColumns
#print axioms LegendreP2.Proofs.G23.allTagColumns_of_cell_bounds
#print axioms LegendreP2.Proofs.G23.all_tag_sieve_cutoff
#print axioms LegendreP2.Proofs.G23.assemble_columns
#print axioms LegendreP2.Proofs.G23.bonBounds
#print axioms LegendreP2.Proofs.G23.bonUnionBound
#print axioms LegendreP2.Proofs.G23.continuousTagRatio
#print axioms LegendreP2.Proofs.G23.cover_mark
#print axioms LegendreP2.Proofs.G23.divSiftMass_le_quotient
#print axioms LegendreP2.Proofs.G23.divSiftMass_le_siftIndicator
#print axioms LegendreP2.Proofs.G23.divSiftMass_nonneg
#print axioms LegendreP2.Proofs.G23.divSiftMass_split
#print axioms LegendreP2.Proofs.G23.exists_cell
#print axioms LegendreP2.Proofs.G23.exists_tagIndex
#print axioms LegendreP2.Proofs.G23.finiteTagDomain
#print axioms LegendreP2.Proofs.G23.low_weight_nonneg
#print axioms LegendreP2.Proofs.G23.low_row_signs
#print axioms LegendreP2.Proofs.G23.lower_boundary_64
#print axioms LegendreP2.Proofs.G23.lower_boundary_finite
#print axioms LegendreP2.Proofs.G23.mark_band_weight
#print axioms LegendreP2.Proofs.G23.mark_cuts
#print axioms LegendreP2.Proofs.G23.mark_nonnegative
#print axioms LegendreP2.Proofs.G23.mark_prices
#print axioms LegendreP2.Proofs.G23.mark_quotient
#print axioms LegendreP2.Proofs.G23.mark_sieve_receipt
#print axioms LegendreP2.Proofs.G23.marked_bound_of_certificate
#print axioms LegendreP2.Proofs.G23.marked_column_of_bounds
#print axioms LegendreP2.Proofs.G23.marked_of_cells
#print axioms LegendreP2.Proofs.G23.marked_subsum_lower
#print axioms LegendreP2.Proofs.G23.marked_zero_iff
#print axioms LegendreP2.Proofs.G23.mem_oddClass_iff
#print axioms LegendreP2.Proofs.G23.min_margin
#print axioms LegendreP2.Proofs.G23.oddEuler_eq_twice_V
#print axioms LegendreP2.Proofs.G23.oddPolynomial_lower
#print axioms LegendreP2.Proofs.G23.ok_mul_iff
#print axioms LegendreP2.Proofs.G23.root_bound_of_certificate
#print axioms LegendreP2.Proofs.G23.root_column_of_bounds
#print axioms LegendreP2.Proofs.G23.root_of_cells
#print axioms LegendreP2.Proofs.G23.row19_cell
#print axioms LegendreP2.Proofs.G23.row19_cell_bounds
#print axioms LegendreP2.Proofs.G23.row19_exp_D
#print axioms LegendreP2.Proofs.G23.row19_exp_Z
#print axioms LegendreP2.Proofs.G23.row19_root
#print axioms LegendreP2.Proofs.G23.row19_weight
#print axioms LegendreP2.Proofs.G23.tagRow_mem
#print axioms LegendreP2.Proofs.G23.tag_endpoints
#print axioms LegendreP2.Proofs.G23.tag_prices
#print axioms LegendreP2.Proofs.G23.tightMarked
#print axioms LegendreP2.Proofs.G23.tight_cell_bounds
#print axioms LegendreP2.Proofs.G23.tight_columns
#print axioms LegendreP2.Proofs.G23.trapezoid_nonneg
#print axioms LegendreP2.Proofs.G23.unitMass_nonneg
#print axioms LegendreP2.Proofs.G23.weighted_mono
#print axioms LegendreP2.Proofs.G23.windowWeight_nonnegative
#print axioms LegendreP2.Proofs.G23.zero_marked
#print axioms LegendreP2.Proofs.G23.zero_marked_column
end LegendreP2.Proofs.G23
