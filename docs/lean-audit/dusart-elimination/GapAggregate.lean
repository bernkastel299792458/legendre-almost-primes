import WavePrefix4000000000_fe44dee1c549b5e0
import GapGate
namespace GapAggregate
theorem verified (x : ℝ) (hx : 2278383 ≤ x) (hu : x < (4000000000 : ℝ)) :
    LegendreInputs.reciprocalBound (1/5) x :=
  WavePrefix4000000000_fe44dee1c549b5e0.verified x hx (lt_of_lt_of_le hu (show (4000000000 : ℝ) ≤ 4000000000 by norm_num))
#print axioms verified
theorem dusart56 : LegendreInputs.Dusart56 := by
  intro x hx
  by_cases h : x < (4000000000 : ℝ)
  · exact verified x hx h
  · exact GapGate.tail x (le_of_not_gt h)
#print axioms dusart56
end GapAggregate
