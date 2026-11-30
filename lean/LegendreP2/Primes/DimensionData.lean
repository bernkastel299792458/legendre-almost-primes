import LegendreP2.Primes.DimensionRows11
import LegendreP2.Primes.ProductGamma
import LegendreP2.Primes.Normalization

/-! F8 / P4. Verified finite moving-endpoint bounds and the actual odd-prime tag cap. -/
namespace LegendreP2.Primes
open DimensionScan

theorem checked_finiteMaximum : finiteMaximum :=
  maximum_of_cap through_2278383 rfl (by decide) exp_euler_bounds.2

theorem checked_finiteDimension100000 : finiteDimension 100000 1.00028 := by
  convert finiteDim_of_local through_2278383.dim100 using 1 <;> norm_num

theorem checked_finiteDimension350000 : finiteDimension 350000 1.00027 := by
  convert finiteDim_of_local through_2278383.dim350 using 1 <;> norm_num

theorem tag463181 {p : ℕ} (h₃ : 3 ≤ p) (hp : p < 463181) :
    Real.log p * oddV p ≤ Real.log 463181 * oddV 463181 := by
  let s : Point := ⟨463180,18,130458708,130458712,48454162715839,48454162751205,6321268291423954800215⟩
  have hV : Valid s := through_463180
  let z : Point := ⟨463181,18,130458729,130458733,0,0,0⟩
  have hl := (logOK_sound (s := z) (by decide +kernel)).1
  have hc : s.cap ≤ s.vl * z.ll := by decide
  have hm := hV.past p (by exact_mod_cast h₃) (by change (p:ℝ) ≤ 463180; exact_mod_cast (show p ≤ 463180 by omega))
  have hh := mul_le_mul hV.prodlo hl (Nat.cast_nonneg _) (by positivity [V_pos ((s.n+1:ℕ):ℝ)])
  have hh' : (s.cap : ℝ) ≤ (s.vl:ℝ)*z.ll := by exact_mod_cast hc
  have endh := hh'.trans hh
  change (s.cap : ℝ) ≤ (Q * V 463181) * (L * Real.log 463181) at endh
  rw [oddV_eq (by exact_mod_cast (show 2 < p by omega)), oddV_eq (by norm_num)]
  unfold mass at hm
  norm_num only [Q, L, Nat.cast_ofNat] at hm endh
  linarith only [hm,endh]

end LegendreP2.Primes
