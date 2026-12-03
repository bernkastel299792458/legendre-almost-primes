import LegendreP2.Proofs.H27a.MarkedBins
import LegendreP2.Proofs.H27a.MarkedCaps
import LegendreP2.Proofs.H27a.FastSupport

/-! S8 §3 and S7 §4. Reuse a dyadic smooth-support table and a common
eighth-step exponential table when paying the original marked weights. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27
set_option maxHeartbeats 1600000

def MarkKey.fastCheck (x : MarkRow) (k : MarkKey) : Bool :=
  decide (850 ≤ k.k ∧ k.k < 1282 ∧ k.eighths < 73 ∧ markCapNum k.eighths ≤ k.capNum ∧
    0 ≤ x.top ∧ (10331/100000)*fastSupport16 x.top ((k.lowEighths:ℚ)/8) 4 ≤ (k.rateNum:ℚ)/10^9)

theorem MarkKey.fastCheck_sound {x : MarkRow} {k : MarkKey} (h : k.fastCheck x = true) :
    k.check x = true := by
  obtain ⟨lo,hi,hg,hcap,hs,hcost⟩ := of_decide_eq_true h
  obtain ⟨ep,ec⟩ := markCap_sound k.eighths hg
  have hc : (markCapNum k.eighths:ℚ)/10^9 ≤ (k.capNum:ℚ)/10^9 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcap) (by norm_num)
  apply decide_eq_true
  refine ⟨lo,hi,ep,ec.trans (mul_le_mul_of_nonneg_right hc ep.le),?_⟩
  exact (mul_le_mul_of_nonneg_left (supportCost_le_fastSupport16 x.top _ hs 4)
    (by norm_num : (0:ℚ) ≤ 10331/100000)).trans hcost

end LegendreP2.Proofs.H27a
