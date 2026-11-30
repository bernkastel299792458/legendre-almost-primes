import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 32.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees32 : List (ℕ × PaymentTree) := [
  (1198, (.slab .profile .profile)),
  (1199, (.slab (.slab .profile .profile) .profile)),
  (1200, (.slab .profile (.slab .profile (.slab .profile .profile)))),
  (1205, (.slab .profile .profile)),
  (1213, (.slab .profile .profile)),
  (1214, (.slab (.slab (.cut .profile .profile) .profile) .profile)),
  (1224, (.slab .profile .profile)),
  (1225, (.slab (.slab (.cut (.cut .profile .profile) (.slab (.cut .profile .profile) (.cut .profile .profile))) (.cut .profile (.slab .profile .profile))) (.slab (.cut .profile .profile) (.cut .profile .profile)))),
  (1235, (.slab .profile .profile)),
  (1236, (.slab (.slab (.cut (.cut (.slab .profile .profile) .profile) (.cut .profile .profile)) (.cut (.cut .profile .profile) (.cut .profile .profile))) (.cut (.slab (.slab .profile .profile) .profile) (.cut .profile .profile)))),
  (1264, (.slab .profile .profile)),
  (1265, (.cut (.slab .profile (.cut .profile .profile)) .profile))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked32 :
    paymentTrees32.all (fun p => indexedPayment 31 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid32 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees32) :
    ∃ c, (packedRow 31).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 31).band.Contains (logX n) →
        singletonPaid (frozenRow 31).band n (rowStep 31 c) :=
  indexedPayment_sound 31 j t (List.all_eq_true.mp paymentChecked32 (j,t) mem)

end LegendreP2.Proofs.H25
