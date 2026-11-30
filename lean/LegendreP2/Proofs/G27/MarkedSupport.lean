import LegendreP2.Proofs.G27.HardSupport

/-! S7 [339,340]. Common hard-window fee per marked prime under the total level constraint. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

def tightAbsoluteRate : ℚ := 6356381852298101934066600184 / 10^32

/-- Shared absolute coefficient on a marked prime, after multiplication
by that prime. The quotient level may vary with the fine upper endpoint. -/
theorem tightMarkedSupportFee (n p : ℕ) (hn : 1 ≤ n) (hc : tightRow.Contains (logX n))
    (hp : p ∈ tightMarkedAxis n) (Y : ℝ) (hY : 0 ≤ Y)
    (hpY : (p:ℝ)*Y ≤ tightRootLevel n) :
    (p:ℝ) * roughModuliCount (tightRow.kernel n).Z (0.10331*Y) ≤
      tightRow.unitMass n * (tightAbsoluteRate : ℝ) := by
  let L := logX n
  let T : ℝ := 317/678
  let τ : ℝ := 13/25
  let A : ℝ := (9216/22050)*0.10331
  have hlo : tightRow.lo = 339 := rfl
  have hτ : tightRow.tau = 13/25 := rfl
  have hδ : tightRow.delta = 0 := rfl
  have hb : tightRow.b = 37/200 := rfl
  have hL : 339 ≤ L := by simpa only [hlo, Rat.cast_ofNat] using hc.1
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnExp : Real.exp (L/2) = n := by
    dsimp [L, logX]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log hn0]
  have unit : tightRow.unitMass n = 2*n/(τ*L) := by
    simp [BandRow.unitMass, hτ, hδ, τ, L]
  have hpZ : (p:ℝ) < (tightRow.kernel n).Z :=
    Nat.lt_ceil.mp (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).1
  have hpL : (p:ℝ) ≤ Real.exp (L/10) := by
    apply hpZ.le.trans
    change Real.exp _ ^ (tightRow.b:ℝ) ≤ _
    rw [← Real.exp_mul, hb, hτ]
    apply Real.exp_le_exp.mpr
    push_cast
    change (13/25:ℝ)*L*(37/200) ≤ L/10
    linarith
  have hMain : L * ((p:ℝ)*Y/n) ≤ 339 * (exp11Cap:ℝ) := by
    calc
      _ ≤ L*(Real.exp (T*L)/n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpY hn0.le) hL0.le
      _ = L * Real.exp (-((1/2-T)*L)) := by
        rw [← hnExp, ← Real.exp_sub]
        congr 2
        ring
      _ ≤ _ := (tightLinExp hL (by norm_num [T] : 1 ≤ (1/2-T)*339)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa only [show -((1/2-T)*339) = -11 by norm_num [T]] using exp11_bound)
          (by norm_num))
  have hTail : L * ((p:ℝ)/n) ≤ 339 * ((exp11Cap:ℝ)^12) := by
    calc
      _ ≤ L*(Real.exp (L/10)/n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpL hn0.le) hL0.le
      _ = L * Real.exp (-((2/5)*L)) := by
        rw [← hnExp, ← Real.exp_sub]
        congr 2
        ring
      _ ≤ 339 * Real.exp (-((2/5)*339)) := tightLinExp hL (by norm_num)
      _ ≤ 339 * ((exp11Cap:ℝ)^12) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          _ ≤ Real.exp (12 * (-11)) := Real.exp_le_exp.mpr (by norm_num)
          _ = (Real.exp (-11))^12 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp11_bound _
  have num : ((13/25)/2)*339*((9216/22050)*(10331/100000)*exp11Cap +
      9216*exp11Cap^12) ≤ tightAbsoluteRate := by decide +kernel
  have hnum := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at hnum
  have scaled : (τ/2)*(A*(L*((p:ℝ)*Y/n)) + 9216*(L*((p:ℝ)/n))) ≤
      (tightAbsoluteRate:ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hMain (by norm_num [A] : 0 ≤ A))
      (mul_le_mul_of_nonneg_left hTail (by norm_num : (0:ℝ) ≤ 9216))) (by norm_num [τ]))
    dsimp [τ, A]
    linarith only [hnum]
  have cap := roughModuli_wheel (tightRow.kernel n).Z (0.10331*Y) (by positivity)
  rw [unit]
  apply (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg p)).trans
  have hτp : 0 < τ := by norm_num [τ]
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left scaled
    (by positivity : 0 ≤ 2*(n:ℝ)/(τ*L)))
  dsimp only [A]
  field_simp [ne_of_gt hn0, ne_of_gt hτp, ne_of_gt hL0]
  <;> ring

end LegendreP2.Proofs.G27
