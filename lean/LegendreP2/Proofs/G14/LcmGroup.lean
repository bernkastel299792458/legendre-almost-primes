import LegendreP2.Skeleton.SieveSquare

/-! G4a, S5 LEDGER_S5 §1 and S7 JOINT_PROOF §I. Regroup the signed
ordered-pair sum by its lcm before applying any bound on the coefficients. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G14

theorem lcm_group (S : Finset ℕ) (w F : ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, w i * w j * F (Nat.lcm i j)) =
    ∑ m ∈ lcmSupport S, lcmCoeff S w m * F m := by
  let L (z : ℕ × ℕ) := Nat.lcm z.1 z.2
  let A (z : ℕ × ℕ) := w z.1 * w z.2
  have hL (z : ℕ × ℕ) (hz : z ∈ S ×ˢ S) : L z ∈ lcmSupport S :=
    mem_image_of_mem _ hz
  calc
    _ = ∑ z ∈ S ×ˢ S, A z * F (L z) := (sum_product ..).symm
    _ = ∑ m ∈ lcmSupport S, ∑ z ∈ (S ×ˢ S).filter (fun z => L z = m),
        A z * F (L z) := (sum_fiberwise_of_maps_to hL _).symm
    _ = _ := by
      apply sum_congr rfl
      intro m _
      have hcoeff : lcmCoeff S w m = ∑ z ∈ (S ×ˢ S).filter (fun z => L z = m), A z := by
        simp [lcmCoeff, sum_filter, sum_product, L, A]
      rw [hcoeff, sum_mul]
      exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

end LegendreP2.Proofs.G14
