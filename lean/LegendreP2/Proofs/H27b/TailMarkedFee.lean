import LegendreP2.Proofs.H27b.TailTariffs
import LegendreP2.Proofs.H27b.MarkedData8

/-! S5 U1b, [950,∞). Transfer the uniform marked shell fees to the shared
coarse-block receipt. -/
namespace LegendreP2.Proofs.H27b
open LegendreP2.Proofs.G27

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem tailMarkedFee (c : S5Cell) (hm : c ∈ (s5Grid 8).marked) :
    Tail.fee true c ≤ markedMoney (markedBook8 c).fee := by
  have ck : (s5Grid 8).marked.all (fun c =>
      decide (Tail.fee true c ≤ markedMoney (markedBook8 c).fee)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ck c hm)

end LegendreP2.Proofs.H27b
