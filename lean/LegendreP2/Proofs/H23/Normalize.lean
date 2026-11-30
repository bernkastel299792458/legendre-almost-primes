import LegendreP2.Proofs.G23.Columns
import LegendreP2.Proofs.H23.Geometry

/-! S9 §4. Convert a lower density at the left end of a closed slab to
the frozen price in units of the actual square window. -/
namespace LegendreP2.Proofs.H23
open LegendreP2.Skeleton LegendreP2.Proofs.G23

noncomputable def windowMass (r : BandRow) (n : ℕ) : ℝ := (1-(r.delta:ℝ))*(2*n)

theorem normalize_price {r : BandRow} {s : Slab} {n : ℕ} {q c : ℚ}
    (hH : 0 ≤ windowMass r n) (ht : 0 < r.tau) (hl : 0 < s.lo)
    (hL : s.Bounds n) (hc : 0 ≤ c) (hq : q ≤ r.tau * s.lo * c) :
    r.unitMass n * q ≤ windowMass r n * c := by
  have ht' := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hL' := (Rat.cast_pos (K := ℝ) |>.mpr hl).trans_le hL.1
  have hprice := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hprice
  change windowMass r n / ((r.tau:ℝ)*logX n) * q ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos ht' hL')]
  calc
    _ ≤ windowMass r n * ((r.tau:ℝ) * logX n * (c:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hH
      exact hprice.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL.1 ht'.le) (Rat.cast_nonneg.mpr hc))
    _ = _ := by ring

theorem root_mass_eq (r : BandRow) (n : ℕ) :
    weightedTotal n r.delta (rootPart (r.kernel n)) =
      ((r.U-r.V : ℚ):ℝ) * weightedTotal n r.delta (divisorTarget 1 (r.kernel n).Z) := by
  simp only [weightedTotal, rootPart, divisorTarget, one_dvd, ite_true, Nat.div_one,
    Finset.mul_sum, Rat.cast_sub]
  exact Finset.sum_congr rfl fun _ _ => by change _*(((r.U:ℝ)-r.V)*_) = _; ring

end LegendreP2.Proofs.H23
