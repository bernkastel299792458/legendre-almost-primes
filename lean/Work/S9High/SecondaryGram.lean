import S9High.GlobalAbel
import S9High.FastLog
import S9High.OpenRates
namespace LegendreP2.Proofs.SecondaryGram
open LegendreP2.Skeleton LegendreP2.Interval G25 K3
set_option maxHeartbeats 0
set_option maxRecDepth 160000

/-- The divisor radius may exceed the prime cutoff in a secondary square. -/
structure Quote where
  radius : ℕ
  cut : ℕ
  logLo : ℚ
  logHi : ℚ
  cutLo : ℚ
  floor : ℚ
  deriving Repr

def Quote.check (s : Quote) (limit : ℕ) : Bool :=
  decide (2 ≤ s.cut ∧ s.cut ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧
    S8FastLog.lower s.radius s.logLo ∧ S8FastLog.upper s.radius s.logHi ∧
    ((s.cut = s.radius ∧ s.floor ≤ s.logLo + GramK3.bonus3 s.radius) ∨
      (7 ≤ s.cutLo ∧ s.cutLo ≤ s.logHi ∧ S8FastLog.lower s.cut s.cutLo ∧
       s.floor ≤ s.logLo + GramK3.bonus3 s.radius - S9AbelGram.loss s.cut s.cutLo s.logHi)))

theorem Quote.sound {s : Quote} {limit : ℕ} (pe : LegendreInputs.PrimeEstimates) (h : s.check limit = true) :
    2 ≤ s.radius ∧ s.cut ≤ limit ∧ 0 < s.floor ∧ (s.floor:ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.cut) := by
  obtain ⟨two,cr,top,gp,lo,hi,choice⟩ := of_decide_eq_true h
  have size := two.trans cr
  have lo' := S8FastLog.lower_sound (by omega : 0<s.radius) lo
  have hi' := S8FastLog.upper_sound (by omega : 0<s.radius) hi
  have full : ((s.logLo + GramK3.bonus3 s.radius:ℚ):ℝ) ≤ gram (gramSupport (s.radius:ℝ) s.radius) := by
    rw [Rat.cast_add]
    exact (add_le_add lo' le_rfl).trans (GramK3.gramBound3 _ (by omega))
  refine ⟨size,top,gp,?_⟩
  rcases choice with ⟨eq,base⟩ | ⟨seven,order,cut,base⟩
  · rw [eq]
    exact ((Rat.cast_le (K:=ℝ)).mpr base).trans full
  · exact ((Rat.cast_le (K:=ℝ)).mpr base).trans (S9AbelGram.globalCertifiedLog pe _ _ _ _ _
      (by omega) cr seven order (S8FastLog.lower_sound (by omega) cut) hi' full)

#print axioms Quote.sound
end LegendreP2.Proofs.SecondaryGram
