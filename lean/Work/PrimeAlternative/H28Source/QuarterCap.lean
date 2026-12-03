import LegendreP2.Proofs.H28.FreqGeometry

namespace LegendreP2.Proofs.H28
noncomputable section

def negQuarterTest (n h : ℕ) (x : ℚ) : Bool := decide (0 ≤ x ∧ 1 ≤ x^4*(n:ℚ)^h)

theorem negQuarterBound (n h : ℕ) (x : ℚ) (hn : 0<n) (ok : negQuarterTest n h x=true) :
    (n:ℝ)^(-((h:ℝ)/4)) ≤ (x:ℝ) := by
  obtain ⟨x0,pay⟩ := of_decide_eq_true ok
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have xp : (0:ℝ) ≤ x := by exact_mod_cast x0
  have chk : (1:ℝ) ≤ (x:ℝ)^4*(n:ℝ)^h := by exact_mod_cast pay
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg np.le _) xp (by decide : 4≠0)).mp
  rw [← Real.rpow_mul_natCast np.le,show -((h:ℝ)/4)*(4:ℕ) = -(h:ℝ) by push_cast; ring,
    Real.rpow_neg np.le,Real.rpow_natCast,← one_div]
  exact (div_le_iff₀ (pow_pos np _)).mpr chk

#print axioms negQuarterBound
end
end LegendreP2.Proofs.H28
