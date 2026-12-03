import RowWheel
import LegendreP2.Proofs.G25.WheelRange

namespace ClosedCusp.ProfileParts
open LegendreP2.Skeleton LegendreP2.Proofs G25 H25

def check : ℕ → BandRow → ℚ → AbelStep → Bool
  | 0,r,b,e => profileTest r b e
  | d+1,r,b,e =>
      let m := (r.lo+b)/2
      check d (restrictWindow r r.lo m) m e && check d (restrictWindow r m b) b e

theorem job (d : ℕ) (r : BandRow) (b : ℚ) (e : AbelStep) (hi : r.hi=some b)
    (ok : check d r b e=true) : WheelCountJob r e := by
  induction d generalizing r b with
  | zero => exact profileTest_wheel hi ok
  | succ d ih =>
    simp only [check,Bool.and_eq_true] at ok
    intro n hn hc q hp
    let m := (r.lo+b)/2
    by_cases h : logX n≤(m:ℝ)
    · exact ih (restrictWindow r r.lo m) m rfl ok.1 n hn ⟨hc.1,by simpa [restrictWindow] using h⟩ q hp
    · exact ih (restrictWindow r m b) b rfl ok.2 n hn ⟨le_of_not_ge h,by simpa [restrictWindow] using hc.2 b (by simp [hi])⟩ q hp

#print axioms job
end ClosedCusp.ProfileParts
