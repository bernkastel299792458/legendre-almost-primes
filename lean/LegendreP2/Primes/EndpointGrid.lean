import LegendreP2.Primes.Endpoints

/-! F8 / P3, finite bridge. Two endpoint comparisons on each (k,k+1]
imply the strict-cutoff estimate for every real argument in that cell. -/
namespace LegendreP2.Primes

def endpointGrid (s c : ℝ) : Prop := ∀ k : ℕ, 2 ≤ k → k < 2278383 →
  Real.exp s ≤ (k : ℝ)+1 →
  -(c / (Real.log ((k : ℝ)+1))^3) ≤
    primeH k - Real.log (Real.log ((k : ℝ)+1)) - mertensConstant ∧
  primeH k - Real.log (Real.log k) - mertensConstant ≤ c / (Real.log ((k : ℝ)+1))^3

theorem strict_on_cell {x : ℝ} {k : ℕ} (hk : (k : ℝ) < x) (hk' : x ≤ (k : ℝ)+1) :
    Hleft x = primeH k := by
  have hx := (Nat.cast_nonneg k (α := ℝ)).trans hk.le
  unfold Hleft primeH
  congr 1
  ext p
  rw [mem_primesLT_real hx, mem_primesLE_real (Nat.cast_nonneg k)]
  apply and_congr_left
  intro _
  refine ⟨fun hp => ?_, fun hp => hp.trans_lt hk⟩
  have hh := hp.trans_le hk'
  exact_mod_cast (show p ≤ k by exact Nat.lt_succ_iff.mp (by exact_mod_cast hh))

theorem finiteEndpoint_of_grid {s c : ℝ} (hs : 3 ≤ s) (hc : 0 ≤ c)
    (h : endpointGrid s c) : finiteEndpoint s c := by
  intro x ha hT
  have hx : 3 < x := by linarith [Real.add_one_le_exp s]
  let k := ⌈x⌉₊ - 1
  have hceil : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hk : (k : ℝ) < x := Nat.lt_ceil.mp (by dsimp [k]; omega)
  have he : k+1 = ⌈x⌉₊ := by dsimp [k]; omega
  have hk' : x ≤ (k : ℝ)+1 := by exact_mod_cast (he ▸ Nat.le_ceil x : x ≤ ((k+1 : ℕ) : ℝ))
  have hk2 : (2 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hkT : (k : ℝ) < 2278383 := hk.trans hT
  obtain ⟨hl,hu⟩ := h k (by exact_mod_cast hk2) (by exact_mod_cast hkT) (ha.trans hk')
  have hlog₁ := Real.log_le_log hk0 hk.le
  have hlog₂ := Real.log_le_log (by linarith : 0 < x) hk'
  have hp := Real.log_pos (show (1 : ℝ) < k by linarith)
  have hh₁ := Real.log_le_log hp hlog₁
  have hh₂ := Real.log_le_log (hp.trans_le hlog₁) hlog₂
  have hbudget : c/(Real.log ((k : ℝ)+1))^3 ≤ c/(Real.log x)^3 :=
    div_le_div_of_nonneg_left hc (pow_pos (hp.trans_le hlog₁) _) (pow_le_pow_left₀ (hp.trans_le hlog₁).le hlog₂ 3)
  rw [strict_on_cell hk hk', abs_le]
  constructor <;> linarith

end LegendreP2.Primes
