import LegendreP2.Final.Main

namespace ConsecutiveSquares.WindowUnion
open LegendreP2 LegendreP2.Skeleton

def Paid (a b : ℚ) : Prop := ∀ n : ℕ, 1 ≤ n → (a:ℝ) ≤ logX n → logX n ≤ (b:ℝ) → Good n

theorem ofBand {r : BandRow} {a b : ℚ} (left : r.lo=a) (right : r.hi=some b)
    (good : ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → Good n) : Paid a b := by
  intro n hn low high
  apply good n hn
  refine ⟨by simpa only [left] using low,?_⟩
  intro x hx
  have eq : b=x := Option.some.inj (right.symm.trans hx)
  simpa only [← eq] using high

theorem join {a b c d : ℚ} (overlap : c≤b) (x : Paid a b) (y : Paid c d) : Paid a d := by
  intro n hn l h
  by_cases m : logX n ≤ (b:ℝ)
  · exact x n hn l m
  · exact y n hn (((Rat.cast_le (K:=ℝ)).mpr overlap).trans (le_of_not_ge m)) h

theorem finish {a b : ℚ} (low : ∀ n : ℕ, 1 ≤ n → logX n ≤ (a:ℝ) → Good n)
    (middle : Paid a b) (high : ∀ n : ℕ, 1 ≤ n → (b:ℝ) ≤ logX n → Good n) : LegendreAlmostPrime := by
  intro n hn
  by_cases x : logX n ≤ (a:ℝ)
  · exact low n hn x
  by_cases y : (b:ℝ) ≤ logX n
  · exact high n hn y
  exact middle n hn (le_of_not_ge x) (le_of_not_ge y)

#print axioms ofBand
#print axioms join
#print axioms finish
end ConsecutiveSquares.WindowUnion
