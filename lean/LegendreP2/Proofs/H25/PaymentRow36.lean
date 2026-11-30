import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 36.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees36 : List (ℕ × PaymentTree) := [
  (1219, (.slab (.slab (.slab .profile (.cut .profile .profile)) (.slab (.cut .profile .profile) .profile)) .profile)),
  (1224, (.slab (.slab (.slab .profile (.cut (.cut .profile .profile) .profile)) (.slab (.cut .profile (.slab .profile .profile)) .profile)) .profile)),
  (1255, (.slab .profile .profile)),
  (1256, (.slab .profile .profile)),
  (1257, (.slab .profile (.slab (.slab (.slab .profile .profile) .profile) .profile))),
  (1264, (.slab .profile (.slab .profile (.slab .profile .profile)))),
  (1270, (.slab (.slab .profile .profile) .profile)),
  (1271, (.slab (.cut (.slab (.slab .profile .profile) .profile) .profile) (.slab (.cut .profile .profile) .profile))),
  (1278, (.slab .profile .profile)),
  (1279, (.slab (.slab (.slab (.slab .profile .profile) .profile) .profile) (.slab .profile .profile))),
  (1280, (.slab (.slab (.cut .profile (.slab .profile .profile)) (.cut .profile .profile)) (.cut .profile .profile))),
  (1289, (.slab .profile .profile)),
  (1290, (.slab (.slab (.cut (.cut (.slab .profile .profile) .profile) (.cut .profile .profile)) (.cut (.cut .profile .profile) (.slab .profile .profile))) (.slab (.cut (.slab .profile .profile) .profile) (.cut .profile .profile))))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked36 :
    paymentTrees36.all (fun p => indexedPayment 35 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid36 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees36) :
    ∃ c, (packedRow 35).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 35).band.Contains (logX n) →
        singletonPaid (frozenRow 35).band n (rowStep 35 c) :=
  indexedPayment_sound 35 j t (List.all_eq_true.mp paymentChecked36 (j,t) mem)

end LegendreP2.Proofs.H25
