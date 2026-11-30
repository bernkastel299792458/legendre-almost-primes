import LegendreP2.Skeleton.BandsBranches
import LegendreP2.Proofs.G22.L8

/-! T1b, S5 ASSEMBLY §§1–2 and S8 CERT_S8 §3. Sum the fine-cell bounds
with the chosen model's signed remainder, then pay it once on the whole block. -/
namespace LegendreP2.Proofs.G22
open LegendreP2.Skeleton

theorem block_of_signed (r : BandRow) (n : ℕ) (b : OuterBlock) (model : OuterKernel)
    (hbase : 1 < (r.kernel n).D) (hf : stepsFit b.lo b.steps b.hi = true)
    (hpay : ∀ s ∈ b.steps, model.paysStep r n s) (hosc : model.paysOscillation r n b) :
    b.Sound r n := by
  exact assembleOuterSteps r n b hbase hf (model.remainderAt r n) hpay hosc

end LegendreP2.Proofs.G22
