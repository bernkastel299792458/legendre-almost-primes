import LegendreP2.Proofs.H25.WheelSquareSupport

/-! S9 §5. Reuse a common Gram support and its smallest residual-prime
amplitude across all cells that select the same integer radii. -/
namespace LegendreP2.Proofs.H25
open Finset

theorem squareCheck_raise {d : SquareData} {K : ℚ} (checked : d.check = true) (h : d.K ≤ K) :
    ({d with K := K} : SquareData).check = true := by
  simp only [SquareData.check,decide_eq_true_eq] at checked ⊢
  obtain ⟨r,c,g,hK,l,G,m,p⟩ := checked
  refine ⟨r,c,g,hK.trans h,l,G,m,?_⟩
  intro i hi
  obtain ⟨hle,hprice⟩ := p i hi
  exact ⟨hle,hprice.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

end LegendreP2.Proofs.H25