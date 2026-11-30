import LegendreP2.Proofs.G27.HardSupport

/-! S7 FOURIER_PROOF §4. Normalize spatial powers by the square-window
length and evaluate at the correct end of [339,340], including zero gaps. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton

def slabExp (e : ℝ) : ℝ := Real.exp (max (339*e) (340*e))

theorem slabEndpoints {n : ℕ} (h : tightRow.Contains (logX n)) :
    339 ≤ logX n ∧ logX n ≤ 340 := by
  constructor
  · simpa only [show tightRow.lo = 339 by rfl, Rat.cast_ofNat] using h.1
  · simpa only [Rat.cast_ofNat] using h.2 (340:ℚ) (by rfl)

theorem slabExp_le {L : ℝ} (hL : 339 ≤ L ∧ L ≤ 340) (e : ℝ) :
    Real.exp (e*L) ≤ slabExp e := by
  apply Real.exp_le_exp.mpr
  by_cases he : 0 < e
  · apply le_trans _ (le_max_right _ _)
    simpa only [mul_comm e] using mul_le_mul_of_nonneg_left hL.2 he.le
  · apply le_trans _ (le_max_left _ _)
    simpa only [mul_comm e] using mul_le_mul_of_nonpos_left hL.1 (le_of_not_gt he)

theorem slabHalf {n : ℕ} (hn : 0 < n) : Real.exp (logX n/2) = n := by
  unfold logX
  rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (Nat.cast_pos.mpr hn)]

theorem slabSpace_bound {n : ℕ} (hn : 0 < n) (hc : tightRow.Contains (logX n))
    (tag σ t d p s : ℝ) (htag : 0 ≤ tag) :
    (tag*Real.exp (σ*logX n))^d * (Real.exp (t*logX n))^p * Real.exp (s*logX n) ≤
      (n:ℝ) * (tag^d * slabExp (d*σ+p*t+s-1/2)) := by
  rw [Real.mul_rpow htag (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
  have he : Real.exp (σ*logX n*d) * Real.exp (t*logX n*p) * Real.exp (s*logX n) =
      Real.exp (logX n/2) * Real.exp ((d*σ+p*t+s-1/2)*logX n) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = tag^d * (Real.exp (logX n/2) * Real.exp ((d*σ+p*t+s-1/2)*logX n)) := by rw [← he]; ring
    _ ≤ tag^d * ((n:ℝ) * slabExp (d*σ+p*t+s-1/2)) := by
      rw [slabHalf hn]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (slabExp_le (slabEndpoints hc) _) (Nat.cast_nonneg _)) (Real.rpow_nonneg htag _)
    _ = _ := by ring

def slabXmax : ℝ := (1+2*Real.exp (-(339/2)))/2

theorem slabUpperPhase {n : ℕ} (hn : 0 < n) (hc : tightRow.Contains (logX n)) :
    (n:ℝ)^2/2+n ≤ Real.exp (logX n)*slabXmax := by
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have hl := (slabEndpoints hc).1
  have hi : 1/(n:ℝ) ≤ Real.exp (-(339/2)) := by
    rw [← slabHalf hn, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (logX n) = (n:ℝ)^2 := Real.exp_log (sq_pos_of_pos hn')
  have h1 := (div_le_iff₀ hn').mp hi
  unfold slabXmax
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hn'.le]

theorem slabBudget {n : ℕ} (hn : 0 < n) (hc : tightRow.Contains (logX n))
    {amt a fee : ℝ} (h : amt ≤ n*a) (ha : 0 ≤ a)
    (hp : (13/25)*170*a ≤ fee) : amt ≤ tightRow.unitMass n*fee := by
  have hL := slabEndpoints hc
  have hL0 : 0 < logX n := by linarith [hL.1]
  have hm : tightRow.unitMass n = 2*n/((13/25)*logX n) := by
    simp [BandRow.unitMass, show tightRow.delta=0 by rfl, show tightRow.tau=13/25 by rfl]
  rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hcap : (13/25)*logX n*a ≤ 2*fee := by
    linarith only [mul_le_mul_of_nonneg_right hL.2 ha, hp]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (13/25:ℝ)*logX n),
    mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α:=ℝ) n)]

end LegendreP2.Proofs.G27
