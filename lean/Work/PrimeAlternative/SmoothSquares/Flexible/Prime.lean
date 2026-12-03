import LegendreP2.Proofs.G28.PrimeBlockCount

namespace PrimeAlternative.PrimeBand
open Finset Real
/-- Retain the logarithmic block width when paying the ge square-weight mass. -/
theorem localReciprocal (pe : LegendreInputs.PrimeEstimates) (x a b : ℝ) (xp : 0 < x) (ap : 0 < a) (ord : a ≤ b)
    (Y : ℝ) (base : 23 ≤ Y) (low : Y ≤ x*a) :
    (∑ p ∈ (LegendreInputs.primesLT (exp (x*b))).filter (fun p : ℕ => exp (x*a) ≤ (p:ℝ)),
      (p:ℝ)⁻¹) ≤ log (b/a)+(42/100)/Y^3 := by
  let l := exp (x*a)
  let h := exp (x*b)
  have bp := ap.trans_le ord
  have lv := mul_le_mul_of_nonneg_left ord xp.le
  have lh : l ≤ h := exp_le_exp.mpr lv
  have lim : exp (23:ℝ) ≤ l := exp_le_exp.mpr (by linarith)
  have pm {z : ℝ} {q : ℕ} : q ∈ LegendreInputs.primesLT z ↔ (q:ℝ)<z ∧ q.Prime := by
    simp only [LegendreInputs.primesLT,Nat.mem_primesBelow,Nat.lt_ceil]
  have sub : LegendreInputs.primesLT l ⊆ LegendreInputs.primesLT h := fun q hq =>
    pm.mpr ⟨(pm.mp hq).1.trans_le lh,(pm.mp hq).2⟩
  have eq : (LegendreInputs.primesLT h).filter (fun p : ℕ => l ≤ (p:ℝ)) =
      LegendreInputs.primesLT h \ LegendreInputs.primesLT l := by
    ext p
    simp only [mem_filter,mem_sdiff,pm]
    exact ⟨fun ⟨a,b⟩ => ⟨a,fun c => b.not_gt c.1⟩,fun ⟨a,b⟩ =>
      ⟨a,le_of_not_gt fun c => b ⟨c,a.2⟩⟩⟩
  change (∑ p ∈ (LegendreInputs.primesLT h).filter (fun p : ℕ => l ≤ (p:ℝ)), (p:ℝ)⁻¹) ≤ _
  rw [eq,sum_sdiff_eq_sub sub]
  change LegendreInputs.Hleft h-LegendreInputs.Hleft l ≤ _
  have ha := (abs_le.mp (pe.h23 _ lim)).1
  have hb := (abs_le.mp (pe.h23 _ (lim.trans lh))).2
  simp only [h,l,LegendreInputs.center, log_exp] at ha hb
  have yp : 0<Y := by linarith
  have fee (z : ℝ) (hz : Y ≤ z) : (21/100:ℝ)/z^3 ≤ (21/100)/Y^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have ratio : log (x*b)-log (x*a)=log (b/a) := by
    rw [log_mul xp.ne' bp.ne',log_mul xp.ne' ap.ne',log_div bp.ne' ap.ne']; ring
  dsimp only [h,l]
  rw [show (42/100:ℝ)/Y^3 = 2*((21/100)/Y^3) by ring]
  linarith only [ha,hb,ratio,fee _ low,fee _ (low.trans lv)]

#print axioms localReciprocal
end PrimeAlternative.PrimeBand
