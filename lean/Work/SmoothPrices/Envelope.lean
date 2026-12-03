import LegendreP2.Proofs.Q7.PairBlocks
import LegendreP2.Proofs.Q7.OddGlue
import LegendreP2.Proofs.Q4.Common

namespace K1Next.SmoothPrices
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section

def envelope : BandRow := {Q4.k1Row 0 with lo:=325, hi:=some 565}

def window (lower upper grant cost : ℚ) : BandRow :=
  {envelope with lo:=lower, hi:=some upper, grant:=grant, cost:=cost}

theorem inside {lower upper grant cost : ℚ} (left : 325≤lower) (right : upper≤565)
    {n : ℕ} (hc : (window lower upper grant cost).Contains (logX n)) :
    envelope.Contains (logX n) := by
  refine ⟨(Rat.cast_le.mpr left).trans hc.1, ?_⟩
  intro h hh
  change some (565:ℚ)=some h at hh
  cases hh
  exact (hc.2 upper rfl).trans (Rat.cast_le.mpr right)

theorem original (i : Fin 6) : ∃ l h g c : ℚ, Q4.k1Row i.val = window l h g c ∧
    325≤l ∧ h≤565 := by
  fin_cases i <;> exact ⟨_,_,_,_,rfl,by decide +kernel,by decide +kernel⟩
#print axioms inside
#print axioms original
end
end K1Next.SmoothPrices
