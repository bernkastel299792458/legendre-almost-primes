import LegendreP2.Proofs.G25.KnotsFrozen
import LegendreP2.Proofs.G25.DataChecks

/-! S9 audit9 §2. Real prime-prefix and log-increment bounds for every
integer on the two priority rows. The finite ledger checks at these indices
are independent kernel-checked theorems in DataChecks. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

theorem frozen_knots (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (i : Fin 38)
    (fit : (frozenReceipt i).check (frozenRow i).band = true) (n : ℕ)
    (hc : (frozenRow i).band.Contains (logX n)) : (frozenReceipt i).Knots (frozenRow i).band n := by
  have tab := table (frozenRow i) (List.getElem_mem ..)
  obtain ⟨_, ht, _, _, _, _, hv, hva, hab, _⟩ := tab.1
  exact (packedRow i).knots_of_fees pe _ ht.le ((hv.trans hva).trans_le hab)
    (Bool.and_eq_true_iff.mp fit).1 (frozen_smallFees table pe i fit) n hc

theorem knots46_50 (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hc : (frozenRow 18).band.Contains (logX n)) : (frozenReceipt 18).Knots (frozenRow 18).band n :=
  frozen_knots table pe 18 frozen_check19 n hc

theorem knots105_108 (table : type_of% lowTableChecks) (pe : LegendreInputs.PrimeEstimates) (n : ℕ)
    (hc : (frozenRow 31).band.Contains (logX n)) : (frozenReceipt 31).Knots (frozenRow 31).band n :=
  frozen_knots table pe 31 frozen_check32 n hc

end LegendreP2.Proofs.G25
