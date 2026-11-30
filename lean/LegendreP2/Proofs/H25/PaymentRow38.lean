import LegendreP2.Proofs.H25.Payment

/-! S9 §5. Additional singleton payments in one-based row 38.
Generated from the frozen grid by payment_tree.py. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

def paymentTrees38 : List (ℕ × PaymentTree) := [
  (1246, (.slab (.slab .profile (.slab (.cut .profile .profile) .profile)) .profile)),
  (1293, (.slab .profile .profile)),
  (1294, (.slab .profile .profile)),
  (1295, (.slab .profile (.slab .profile (.cut .profile .profile)))),
  (1302, (.slab .profile .profile)),
  (1303, (.slab (.slab (.cut .profile (.slab .profile .profile)) (.cut .profile .profile)) (.cut .profile .profile))),
  (1312, (.slab (.cut .profile .profile) (.cut .profile .profile)))]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem paymentChecked38 :
    paymentTrees38.all (fun p => indexedPayment 37 p.1 p.2) = true := by
  decide +kernel

theorem paymentPaid38 (j : ℕ) (t : PaymentTree) (mem : (j,t) ∈ paymentTrees38) :
    ∃ c, (packedRow 37).codes[j]? = some c ∧
      ∀ n : ℕ, 1 ≤ n → (frozenRow 37).band.Contains (logX n) →
        singletonPaid (frozenRow 37).band n (rowStep 37 c) :=
  indexedPayment_sound 37 j t (List.all_eq_true.mp paymentChecked38 (j,t) mem)

end LegendreP2.Proofs.H25
