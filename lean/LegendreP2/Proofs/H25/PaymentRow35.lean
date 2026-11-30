import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 35.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees35 : List (ℕ × PaymentTree) := [
  (1239, (.slab .profile .profile)),
  (1254, (.slab (.slab .profile .profile) .profile)),
  (1255, (.slab (.cut (.slab (.slab .profile .profile) .profile) .profile) (.cut .profile .profile))),
  (1263, (.slab (.cut .profile .profile) .profile)),
  (1274, (.slab (.slab .profile .profile) .profile))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked35 :
    paymentTrees35.all (fun p => indexedPayment 34 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid35 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees35) :
    ∃ c, (packedRow 34).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 34).band.Contains (logX n) →
        singletonPaid (frozenRow 34).band n (rowStep 34 c) :=
  indexedPayment_sound 34 j t (List.all_eq_true.mp paymentChecked35 (j,t) mem)

end LegendreP2.Proofs.H25
