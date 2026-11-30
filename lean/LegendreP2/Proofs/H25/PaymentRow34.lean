import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 34.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees34 : List (ℕ × PaymentTree) := [
  (1212, (.slab .profile .profile)),
  (1213, (.slab (.slab .profile (.cut (.slab (.slab .profile .profile) .profile) .profile)) (.slab (.slab (.cut .profile .profile) .profile) .profile))),
  (1217, (.slab .profile (.slab .profile .profile))),
  (1229, (.slab .profile .profile)),
  (1236, (.slab .profile .profile)),
  (1237, (.slab (.slab .profile .profile) .profile)),
  (1238, (.slab (.cut (.slab (.cut .profile .profile) .profile) .profile) (.cut .profile (.slab (.slab .profile .profile) .profile)))),
  (1244, (.slab .profile .profile)),
  (1245, (.slab (.cut .profile .profile) (.slab .profile .profile))),
  (1254, (.slab (.cut .profile .profile) (.slab .profile .profile))),
  (1292, (.cut .profile .profile))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked34 :
    paymentTrees34.all (fun p => indexedPayment 33 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid34 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees34) :
    ∃ c, (packedRow 33).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 33).band.Contains (logX n) →
        singletonPaid (frozenRow 33).band n (rowStep 33 c) :=
  indexedPayment_sound 33 j t (List.all_eq_true.mp paymentChecked34 (j,t) mem)

end LegendreP2.Proofs.H25
