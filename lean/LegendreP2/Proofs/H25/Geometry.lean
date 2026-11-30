import LegendreP2.Proofs.G01.N1
import LegendreP2.Proofs.G21.Band

/-! S9 §1. Convert the exact exponential Taylor check to the degree bound
using the proved G01 leaf for the partial sum. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton

theorem verifiedDegree (r : BandRow) (terms : ℕ) (h : r.DegreeTest terms) : r.DegreeOK := by
  obtain ⟨he, hl, ht⟩ := h
  have hE := G01.expLowerSum_sound (r.lo/2) terms (by positivity)
  have hT : (2 : ℝ) < (r.eps : ℝ) * r.lo * (expLowerSum (r.lo/2) terms : ℝ) :=
    by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (r.eps : ℝ) * r.lo := by positivity
  have hM := mul_le_mul_of_nonneg_left hE hP
  unfold BandRow.DegreeOK
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le hM)

end LegendreP2.Proofs.H25
