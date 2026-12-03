import Mathlib.Tactic

namespace ClosedCusp.ZeroPanels

/-- An upper bound for the original minimum of its linear and quadratic prime weights. -/
def leaf (A B E C V K l h : ℚ) : Bool := decide (
    0 ≤ l ∧ 0 < E ∧ 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ A+B*l ∧
    min (h/E-V) (C*(h/E)^2) ≤ K*(A+B*l)^2)

def check (A B E C V K : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => leaf A B E C V K l h
  | d+1,l,h => leaf A B E C V K l h ||
    (check A B E C V K d l ((l+h)/2) && check A B E C V K d ((l+h)/2) h)

private theorem single {A B E C V K l h : ℚ} {x w s : ℝ}
    (ok : leaf A B E C V K l h = true) (xl : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ))
    (lin : w ≤ x/E-V) (quad : w ≤ C*(x/E)^2) (low : (A:ℝ)+B*x ≤ s) :
    w ≤ K*s^2 := by
  obtain ⟨l0,e0,c0,b0,k0,base,test⟩ := of_decide_eq_true ok
  have e : 0<(E:ℝ) := by exact_mod_cast e0
  have cn : 0≤(C:ℝ) := by exact_mod_cast c0
  have bn : 0≤(B:ℝ) := by exact_mod_cast b0
  have kn : 0≤(K:ℝ) := by exact_mod_cast k0
  have pn : 0≤(A:ℝ)+B*l := by exact_mod_cast base
  have ls := div_le_div_of_nonneg_right xh e.le
  have xn : 0 ≤ x/E := div_nonneg ((Rat.cast_nonneg.mpr l0).trans xl) e.le
  have upper := le_min (lin.trans (sub_le_sub_right ls _))
    (quad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xn ls 2) cn))
  have priced : min ((h:ℝ)/E-V) (C*((h:ℝ)/E)^2) ≤ K*((A:ℝ)+B*l)^2 := by exact_mod_cast test
  have small := (add_le_add_right (mul_le_mul_of_nonneg_left xl bn) (A:ℝ)).trans low
  exact upper.trans (priced.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn small 2) kn))

theorem sound {A B E C V K l h : ℚ} {x w s : ℝ} (d : ℕ)
    (ok : check A B E C V K d l h = true) (xl : (l:ℝ) ≤ x) (xh : x ≤ (h:ℝ))
    (lin : w ≤ x/E-V) (quad : w ≤ C*(x/E)^2) (low : (A:ℝ)+B*x ≤ s) :
    w ≤ K*s^2 := by
  induction d generalizing l h with
  | zero => exact single ok xl xh lin quad low
  | succ d ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok | ⟨left,right⟩
    · exact single ok xl xh lin quad low
    · by_cases mid : x ≤ (((l+h)/2:ℚ):ℝ)
      · exact ih left xl mid
      · exact ih right (le_of_not_ge mid) xh

#print axioms sound
end ClosedCusp.ZeroPanels
