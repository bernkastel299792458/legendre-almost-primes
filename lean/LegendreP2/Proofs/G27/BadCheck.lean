import LegendreP2.Skeleton.Bands
import LegendreP2.Interval.Exp

/-! S1 WEIGHTS §3 and S5 ASSEMBLY §§1,4. The quadratic branch of W3
on a full row, with kernel-checked outward rounding at the left endpoint. -/
namespace LegendreP2.Proofs.G27

open LegendreP2.Skeleton

private def roundDown (x : ℚ) : ℚ := (⌊x * 10^18⌋ : ℤ) / (10^18 : ℚ)

private theorem roundDown_le (x : ℚ) : roundDown x ≤ x := by
  exact (div_le_iff₀ (by norm_num : (0:ℚ) < 10^18)).mpr (Int.floor_le _)

private def doubleExp (q : ℚ) : ℕ → ℚ
  | 0 => max 0 (roundDown (LegendreP2.Interval.expPoint 17 q).lo)
  | i+1 => max 0 (roundDown (doubleExp q i ^ 2))

private theorem doubleExp_sound (q : ℚ) (i : ℕ) :
    (0 : ℝ) ≤ (doubleExp q i : ℝ) ∧
    (doubleExp q i : ℝ) ≤ Real.exp ((2:ℝ)^i * q) := by
  induction i with
  | zero =>
    simp only [doubleExp, Rat.cast_max, Rat.cast_zero, pow_zero, one_mul]
    exact ⟨le_max_left .., max_le (Real.exp_pos _).le
      ((Rat.cast_le.mpr (roundDown_le _)).trans (LegendreP2.Interval.expPoint_sound 17 q).1)⟩
  | succ i ih =>
    simp only [doubleExp, Rat.cast_max, Rat.cast_zero]
    refine ⟨le_max_left .., max_le (Real.exp_pos _).le ?_⟩
    apply (Rat.cast_le.mpr (roundDown_le _)).trans
    rw [Rat.cast_pow, show (2:ℝ)^(i+1) * q = 2^i*q + 2^i*q by ring, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ ih.1 ih.2 2

def badExpLower (q : ℚ) : ℚ := doubleExp (q/256) 8

theorem badExpLower_sound (q : ℚ) : (badExpLower q : ℝ) ≤ Real.exp (q : ℝ) := by
  have h := (doubleExp_sound (q/256) 8).2
  rw [Rat.cast_div, Rat.cast_ofNat, show (2:ℝ)^8*((q:ℝ)/256) = q by ring] at h
  exact h

/-- The admissibility inequalities, the W3 cutoffs, and a rational upper
bound for both terms, in units of window mass divided by log D. -/
def BadCheck (r : BandRow) (p : PositiveReceipt) : Prop :=
  let e := r.tau * r.lo
  let z := badExpLower (r.a * e)
  let t := badExpLower (r.lo / 6)
  r.Admissible ∧ 6 ≤ r.lo ∧ 1 ≤ r.a * e ∧ r.a * r.tau ≤ 1/3 ∧
    4 ≤ z ∧ 0 < t ∧
    2*(r.U-r.V)*e/t +
      9*r.curve*(r.U-1/3)*(r.a^2 + 2*r.a/e + 2/e^2)*e/(z-1)
      ≤ (1-r.delta)*p.bad

instance (r : BandRow) (p : PositiveReceipt) : Decidable (BadCheck r p) := by
  unfold BadCheck
  infer_instance

/-- Tangent inequality applied to the exponential increment; it controls
the linear factor in both the main term and the large-square tail. -/
private theorem linear_exp_growth {v x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hv : 1 ≤ v*x) :
    y * Real.exp (v*x) ≤ x * Real.exp (v*y) := by
  have hd := Real.add_one_le_exp (v*(y-x))
  have hxy' := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hxy)
  have h : y ≤ x * Real.exp (v*(y-x)) := by nlinarith [mul_le_mul_of_nonneg_left hd hx.le]
  calc
    _ ≤ x * Real.exp (v*(y-x)) * Real.exp (v*x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem rowKernelValid (r : BandRow) (n : ℕ) (h : r.Admissible)
    (hL : 0 < (r.tau : ℝ) * logX n) : (r.kernel n).Valid := by
  rcases h with ⟨_, _, _, _, _, hc, hv, hva, hab, hb, hu, hu', _, _⟩
  have hD := Real.one_lt_exp_iff.mpr hL
  have hvu := lt_trans hva (lt_of_le_of_lt hab (lt_trans hb hu))
  have hbu := (lt_trans hb hu).le
  refine ⟨hD, ?_, Rat.cast_lt.mpr hvu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (r.V : ℝ)
    simpa only [Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hv
  · change (r.U : ℝ) < 1
    simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hu'
  · change 1/3 < (r.U : ℝ)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hu
  · change (r.g : ℝ) = 2 * (r.U : ℝ) + (r.V : ℝ)
    unfold BandRow.V BandRow.U
    push_cast
    ring
  · change (1:ℝ) = (r.U : ℝ) + 2 * (r.V : ℝ)
    unfold BandRow.V
    push_cast
    ring
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hva.le)
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hab)
  · change (Real.exp _ ^ (r.b : ℝ)) ^ (3:ℕ) < Real.exp _
    rw [← Real.exp_mul]
    rw [← Real.exp_nat_mul, Real.exp_lt_exp]
    have hb' : (r.b : ℝ) < 1/3 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast
    nlinarith [mul_pos hL (sub_pos.mpr hb')]
  · exact Real.rpow_le_rpow_of_exponent_le hD.le (Rat.cast_le.mpr hbu)
  · change 0 ≤ (r.curve : ℝ)
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hc

private theorem quadratic_bound {u e ell a : ℝ} (h0 : 0 ≤ u) (he : 0 < e)
    (hle : e ≤ ell) (ha : u ≤ a * ell) :
    (u^2+2*u+2)/ell^2 ≤ a^2 + 2*a/e + 2/e^2 := by
  have hell := he.trans_le hle
  have hratio := (div_le_iff₀ hell).mpr ha
  have hap := (div_nonneg h0 hell.le).trans hratio
  have hinv : 1/ell ≤ 1/e := one_div_le_one_div_of_le he hle
  calc
    _ = (u/ell)^2 + 2*(u/ell)*(1/ell) + 2*(1/ell)^2 := by ring
    _ ≤ a^2 + 2*a*(1/e) + 2*(1/e)^2 := by gcongr
    _ = _ := by ring

/-- The rational cutoff tests imply the actual BadSquareJob for every
integer on the row. Only the bad-square field W3 of SelbergAPI is used. -/
theorem badCheck_sound (sq : SelbergAPI) (r : BandRow) (p : PositiveReceipt)
    (h : BadCheck r p) : BadSquareJob r p := by
  rcases h with ⟨hadm, hloQ, ha0Q, hcutQ, hzQ, htQ, hcapQ⟩
  intro n hn hrow
  let L := logX n
  let l := (r.lo : ℝ)
  let ell := (r.tau : ℝ) * L
  let e := (r.tau : ℝ) * l
  let a := (r.a : ℝ)
  let Z := (badExpLower (r.a * (r.tau*r.lo)) : ℝ)
  let T := (badExpLower (r.lo/6) : ℝ)
  let z := Real.exp (a*ell)
  let A := 9*(r.curve : ℝ)*((r.U : ℝ)-1/3)
  let B := a^2+2*a/e+2/e^2
  let W := (r.U : ℝ) - (r.V : ℝ)
  have htau : (0:ℝ) < r.tau := by exact_mod_cast hadm.2.1
  have hlo : 6 ≤ l := by simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hloQ
  have hl : 0 < l := by linarith
  have hL : l ≤ L := hrow.1
  have hel : e ≤ ell := mul_le_mul_of_nonneg_left hL htau.le
  have he : 0 < e := mul_pos htau hl
  have hell := he.trans_le hel
  have ha : 1 ≤ a * e := by
    simpa only [Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr ha0Q
  have hapos : 0 < a := pos_of_mul_pos_left (by linarith : 0 < a*e) he.le
  have hk := rowKernelValid r n hadm hell
  have hkz : (r.kernel n).z = z := by
    change Real.exp ell ^ a = Real.exp (a*ell)
    rw [← Real.exp_mul, mul_comm]
  have hlogD : Real.log (r.kernel n).D = ell := Real.log_exp _
  have hZ : 4 ≤ Z := by simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzQ
  have hT : 0 < T := by simpa only [Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr htQ
  have hzlo : Z ≤ Real.exp (a*e) := by
    simpa [Z,a,e,l] using badExpLower_sound (r.a*(r.tau*r.lo))
  have htlo : T ≤ Real.exp (l/6) := by
    simpa [T,l] using badExpLower_sound (r.lo/6)
  have hz : Z ≤ z := hzlo.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hel hapos.le))
  have hzpos : 0 < z-1 := by linarith
  have hW3z : Real.exp 1 ≤ (r.kernel n).z-1 := by
    rw [hkz]
    linarith [Real.exp_one_lt_three]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < (n:ℝ)^2 := by positivity
  have hcut : (r.kernel n).z ≤ ((n:ℝ)^2)^(1/3:ℝ) := by
    rw [hkz, Real.rpow_def_of_pos hx]
    apply Real.exp_le_exp.mpr
    change a*((r.tau : ℝ)*L) ≤ L*(1/3)
    have h1 : a*(r.tau : ℝ) ≤ 1/3 := by
      simpa only [Rat.cast_one,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hcutQ
    linarith only [mul_le_mul_of_nonneg_right h1 (hl.trans_le hL).le,
      show a*((r.tau : ℝ)*L) = a*(r.tau : ℝ)*L by ring]
  have hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2 := by
    constructor
    · simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hadm.2.2.2.1
    · simpa only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hadm.2.2.2.2.1
  have hraw := sq.bad n r.delta (r.kernel n) hk (by omega) hδ hW3z hcut
  have hW : 0 ≤ W := sub_nonneg.mpr hk.ordered.le
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by norm_num) hk.curvature) (sub_nonneg.mpr hk.u_third.le)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hprice : 2*W*e/T + A*B*e/(Z-1) ≤ (1-(r.delta:ℝ))*(p.bad:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_div,
      Rat.cast_add,Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr hcapQ
  have hzratio : ell/(z-1) ≤ e/(Z-1) := by
    apply (div_le_div_iff₀ hzpos (by linarith)).mpr
    have hg := linear_exp_growth he hel ha
    change ell * Real.exp (a*e) ≤ e*z at hg
    nlinarith only [hg, mul_le_mul_of_nonneg_left hzlo hell.le, hel]
  have htratio : ell/Real.exp (L/6) ≤ e/T := by
    apply (div_le_div_iff₀ (Real.exp_pos _) hT).mpr
    have hg := linear_exp_growth (v := (1/6:ℝ)) hl hL (by linarith)
    rw [one_div_mul_eq_div, one_div_mul_eq_div] at hg
    dsimp [ell,e]
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ htau.le
    exact (mul_le_mul_of_nonneg_left htlo (hl.trans_le hL).le).trans hg
  have hpower : ((n:ℝ)^2)^(-(1/6:ℝ)) = (Real.exp (L/6))⁻¹ := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_neg]
    congr 1
    change L * -(1 / 6 : ℝ) = -(L / 6)
    ring
  have htlog : 0 ≤ Real.log (z-1) := Real.log_nonneg (by linarith)
  have hilog : Real.log (z-1) ≤ a*ell := by
    rw [← Real.log_exp (a*ell)]
    exact Real.log_le_log hzpos (by change z-1 ≤ z; linarith)
  have hq := quadratic_bound htlog he hel hilog
  have hn1 : 1/(n:ℝ) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn)
  let S := min (W/(z-1)) (A/ell^2*((Real.log (z-1))^2+2*Real.log (z-1)+2)/(z-1))
  have hs : ell * S ≤ A*B*e/(Z-1) := by
    calc
      _ ≤ ell*(A/ell^2*((Real.log (z-1))^2+2*Real.log (z-1)+2)/(z-1)) :=
        mul_le_mul_of_nonneg_left (min_le_right ..) hell.le
      _ = A*(((Real.log (z-1))^2+2*Real.log (z-1)+2)/ell^2)*(ell/(z-1)) := by ring
      _ ≤ A*B*(e/(Z-1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq hA) hzratio (by positivity)
          (mul_nonneg hA hB)
      _ = _ := by ring
  have htail : ell * (W*(1+1/(n:ℝ))*(Real.exp (L/6))⁻¹) ≤ 2*W*e/T := by
    calc
      _ = W*(1+1/(n:ℝ))*(ell/Real.exp (L/6)) := by ring
      _ ≤ (W*2)*(e/T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hW) htratio (by positivity) (by positivity)
      _ = _ := by ring
  simp only [] at hraw
  rw [hpower, hlogD, hkz] at hraw
  change badTotal n _ _ ≤ 2*(n:ℝ)*(W*(1+1/(n:ℝ))*(Real.exp (L/6))⁻¹ + S) at hraw
  apply hraw.trans
  change 2*(n:ℝ)*_ ≤ (1-(r.delta:ℝ))*(2*(n:ℝ))/ell*(p.bad:ℝ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hell]
  calc
    _ = 2*(n:ℝ)*(ell*(W*(1+1/(n:ℝ))*(Real.exp (L/6))⁻¹) + ell*S) := by ring
    _ ≤ 2*(n:ℝ)*((1-(r.delta:ℝ))*(p.bad:ℝ)) :=
      mul_le_mul_of_nonneg_left ((add_le_add htail hs).trans hprice) (by positivity)
    _ = _ := by ring

end LegendreP2.Proofs.G27
