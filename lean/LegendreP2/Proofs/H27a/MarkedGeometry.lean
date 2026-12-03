import LegendreP2.Proofs.H27a.PrimeAxis
import LegendreP2.Proofs.G27.HardSupport
import LegendreP2.Proofs.G27.BadCheck

/-! S8 §3. Geometry for the marked bin with upper endpoint v and one
lower Rosser query s. The absolute cap pY/n is uniform in the real window. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def markWeight (r : BandRow) (a : ℚ) : ℚ :=
  min (r.U-r.V) (min (a-r.V) (r.curve*9*(r.U-1/3)*a^2))

theorem markWeight_le {r : BandRow} {n p : ℕ} {a : ℚ}
    (hell : 0 < (r.tau:ℝ)*logX n) (hcut : r.cut n a ≤ p)
    (hc : 0 ≤ r.curve) (hU : 1/3 ≤ r.U) (ha : 0 ≤ a) :
    (markWeight r a : ℝ) ≤ (r.kernel n).w p := by
  have hz := cut_exp r n a
  have ht := Real.log_le_log (hz ▸ Real.exp_pos _) hcut
  rw [hz, Real.log_exp] at ht
  have hratio := (le_div_iff₀ hell).mpr ht
  have hcoef : 0 ≤ (r.curve:ℝ)*9*((r.U:ℝ)-1/3) := by
    have hc' := Rat.cast_nonneg (K:=ℝ) |>.mpr hc
    have hu : (1/3:ℝ) ≤ (r.U:ℝ) := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hU
    positivity
  change ((min (r.U-r.V) (min (a-r.V) (r.curve*9*(r.U-1/3)*a^2)):ℚ):ℝ) ≤
    min ((r.U:ℝ)-r.V) (min (Real.log p/Real.log (Real.exp _)-r.V) _)
  simp only [Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, BandRow.kernel, Real.log_exp]
  apply min_le_min le_rfl
  exact min_le_min (sub_le_sub_right hratio _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr ha) hratio 2) hcoef)

theorem markLevel {r : BandRow} {n p : ℕ} {v s g A : ℚ}
    (hn : 0 < n) (hL : (r.lo:ℝ) ≤ logX n) (hlo : 0 < r.lo)
    (hcut : (p:ℝ) ≤ r.cut n v) (hg : 0 ≤ g)
    (hgap : g ≤ (1/2 - v*r.tau - s*r.b*r.tau)*r.lo)
    (hexp : (Real.exp (-(g:ℝ))) ≤ (A:ℝ)) :
    (p:ℝ) * Real.exp ((s:ℝ)*((r.b:ℝ)*((r.tau:ℝ)*logX n))) ≤ n*(A:ℝ) := by
  have hgn : 0 ≤ 1/2 - v*r.tau-s*r.b*r.tau :=
    nonneg_of_mul_nonneg_left (hg.trans hgap) hlo
  have hg' : (g:ℝ) ≤ (1/2-(v:ℝ)*r.tau-s*r.b*r.tau)*r.lo := by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr hgap
  have hgn' : (0:ℝ) ≤ 1/2-(v:ℝ)*r.tau-s*r.b*r.tau := by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_nonneg (K:=ℝ)).mpr hgn
  have hpay := hg'.trans (mul_le_mul_of_nonneg_left hL hgn')
  have hnexp : Real.exp (logX n / 2) = n := by
    rw [logX, Real.log_pow]; push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (Nat.cast_pos.mpr hn)]
  apply (mul_le_mul_of_nonneg_right hcut (Real.exp_pos _).le).trans
  rw [cut_exp, ← Real.exp_add, ← hnexp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hpay])

def markAmp (δ A : ℚ) : ℚ := if δ=0 then 1 else min 1 ((10331/100000)*A/(4*δ))

theorem markAmp_sound {n p : ℕ} {δ A : ℚ} {Y : ℝ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hlevel : (p:ℝ)*Y ≤ n*(A:ℝ)) :
    modulusAmplitude n p δ (0.10331*Y) ≤ (markAmp δ A : ℝ) := by
  by_cases hed : δ=0
  · simp [hed, markAmp, modulusAmplitude]
  · have hpos : 0 < (δ:ℝ) := Rat.cast_pos.mpr (lt_of_le_of_ne hδ (Ne.symm hed))
    have hpos' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    simp only [markAmp, hed, ↓reduceIte, Rat.cast_min, Rat.cast_mul, Rat.cast_one,
      Rat.cast_div, Rat.cast_ofNat, modulusAmplitude, if_neg hpos.ne']
    apply min_le_min_left
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlevel (mul_nonneg (by norm_num : (0:ℝ)≤8*0.10331) hpos.le)]

theorem markExpCap {g A : ℚ} (h : 0 < G27.badExpLower g)
    (hA : 1 ≤ A * G27.badExpLower g) : Real.exp (-(g:ℝ)) ≤ (A:ℝ) := by
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (Rat.cast_pos.mpr h) (G27.badExpLower_sound g)).trans
    ((div_le_iff₀ (Rat.cast_pos.mpr h)).mpr (by exact_mod_cast hA))

end LegendreP2.Proofs.H27a