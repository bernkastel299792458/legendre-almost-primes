import LegendreP2.Proofs.G28.Rows

/-! S5 ASSEMBLY §4. Carry the registered prices through to the actual
negative column with the unrounded receipt amount. The four G22 results
are explicit parameters of their original skeleton types. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

theorem negativeTotal_le_amount (knots : type_of% highKnotSound)
    (block : type_of% block_of_signed) (combine : type_of% combineOuter)
    (abel : type_of% freezeAbel)
    (h : LegendreInputs.PrimeEstimates) (r : BandRow) (ha : r.Admissible)
    (p : OuterPlan) (reg : NegativeRegistration r p) (n : ℕ)
    (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hd : 1 < (r.kernel n).D)
    (hm : 0 ≤ r.unitMass n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * p.receipt.amount := by
  have ck := reg.check
  simp only [OuterPlan.check, Bool.and_eq_true] at ck
  have receipt := ck.1.1
  simp only [NegativeReceipt.check, Bool.and_eq_true, decide_eq_true_eq] at receipt
  have bounds : ∀ b ∈ p.receipt.blocks, b.Sound r n := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have fit := List.all_eq_true.mp ck.1.2 j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
    apply block r n j.block j.model hd fit.1.2 (fun s hs => reg.price j hj s hs n hn hc)
    by_cases hmodel : j.model = .pointwise
    · rw [hmodel]
      exact pointwiseOsc r n j.block hm fit.2
    · exact reg.osc j hj hmodel n hn hc
  apply (combine p.receipt r n hd receipt.1 bounds).trans
  apply mul_le_mul_of_nonneg_left _ hm
  rw [NegativeReceipt.amount, Rat.cast_add]
  exact add_le_add_left (abel p.receipt r n hd receipt.1 receipt.2.1
    (knots h r ha p ck.2 n hn hc)) _

#print axioms negativeTotal_le_amount

end LegendreP2.Proofs.G28
