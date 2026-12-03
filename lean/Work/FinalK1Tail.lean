import HardTail
import MultiRemaining
namespace K1Tail
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
open K1Assembly
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 400000
structure RemainingK1 : Prop where
  price : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j k : ℕ) (b : BlockJob) (e : AbelStep),
    (multiPlan i).jobs[j]? = some b → b.block.steps[k]? = some e →
    j ∉ slots i → ¬ extra i j k → ¬ multiSquareSlot i j → PrimeHeightJob (Q4.k1Row i.val) b e
  osc : LegendreInputs.PrimeEstimates → ∀ (i : Fin 6) (j : ℕ) (b : BlockJob),
    (multiPlan i).jobs[j]? = some b → j ∉ slots i → b.model ≠ .pointwise → ¬ multiOscSlot i j →
      OscillationJob (Q4.k1Row i.val) b
  hard : Hard.Remaining

theorem remaining_to_final (rem : RemainingK1) : LegendreP2.Final.Pending :=
  K1Assembly.multi_to_pending ⟨rem.price,rem.osc,Hard.registered rem.hard⟩
#print axioms remaining_to_final
end
end K1Tail
