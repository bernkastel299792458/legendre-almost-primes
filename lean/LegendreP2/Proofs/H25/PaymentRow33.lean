import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 33.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees33 : List (ℕ × PaymentTree) := [
  (1173, (.slab (.slab .profile (.slab (.cut .profile .profile) .profile)) .profile)),
  (1178, (.slab (.slab (.slab .profile (.cut .profile .profile)) (.slab (.cut .profile .profile) .profile)) .profile)),
  (1213, (.slab .profile .profile)),
  (1228, (.slab (.slab .profile .profile) .profile)),
  (1229, (.slab (.slab (.slab .profile .profile) .profile) .profile)),
  (1230, (.slab (.slab .profile (.cut .profile .profile)) (.cut .profile .profile))),
  (1231, (.slab .profile (.slab (.cut (.slab (.cut .profile .profile) (.slab .profile .profile)) .profile) (.cut (.slab .profile .profile) (.cut .profile .profile))))),
  (1238, (.slab .profile .profile)),
  (1239, (.slab (.slab (.cut (.slab .profile .profile) (.cut .profile .profile)) (.cut .profile .profile)) (.slab (.cut .profile .profile) .profile))),
  (1249, (.slab (.slab .profile .profile) .profile)),
  (1277, (.cut .profile .profile))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked33 :
    paymentTrees33.all (fun p => indexedPayment 32 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid33 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees33) :
    ∃ c, (packedRow 32).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 32).band.Contains (logX n) →
        singletonPaid (frozenRow 32).band n (rowStep 32 c) :=
  indexedPayment_sound 32 j t (List.all_eq_true.mp paymentChecked33 (j,t) mem)

end LegendreP2.Proofs.H25
