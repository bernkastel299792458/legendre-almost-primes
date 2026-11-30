import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 37.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees37 : List (ℕ × PaymentTree) := [
  (1255, (.slab .profile .profile)),
  (1270, (.slab .profile .profile)),
  (1271, (.slab (.cut .profile .profile) .profile)),
  (1272, (.slab (.slab .profile (.slab .profile (.cut .profile .profile))) (.cut .profile (.slab .profile .profile)))),
  (1273, (.slab .profile (.slab .profile (.cut (.cut (.slab .profile .profile) .profile) .profile)))),
  (1277, (.slab (.slab .profile .profile) .profile)),
  (1278, (.slab (.slab .profile .profile) .profile)),
  (1284, (.cut .profile .profile)),
  (1285, (.slab (.slab (.cut (.cut .profile .profile) (.cut (.slab .profile .profile) (.cut .profile .profile))) (.cut .profile (.cut .profile .profile))) (.cut .profile (.slab .profile .profile)))),
  (1293, (.slab .profile .profile)),
  (1294, (.slab (.cut (.cut .profile .profile) (.slab (.cut .profile .profile) .profile)) (.cut .profile (.slab .profile .profile)))),
  (1303, (.slab .profile .profile))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked37 :
    paymentTrees37.all (fun p => indexedPayment 36 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid37 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees37) :
    ∃ c, (packedRow 36).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 36).band.Contains (logX n) →
        singletonPaid (frozenRow 36).band n (rowStep 36 c) :=
  indexedPayment_sound 36 j t (List.all_eq_true.mp paymentChecked37 (j,t) mem)

end LegendreP2.Proofs.H25
