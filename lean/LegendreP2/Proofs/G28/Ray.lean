import LegendreP2.Skeleton.BandsData

/-! S5 ASSEMBLY §3. The four terminal absolute-square blocks attain total
exponent 1/2. The inverse Gram factor still decreases on the closed ray.
The coefficient norm K, slope g, and nonnegative intercept d are the data
of the separate Gram and numerator estimates. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton

def rayRow : BandRow := s5Rows[8]

/-- Right exponent and radius from q_ledger.csv, L=950, blocks 114+i.
The recorded sieve cap equals the radius for each of these four choices. -/
def rayAbsoluteGeometry : Fin 4 → ℚ × ℚ :=
  ![(9/10, 97/5340), (29/32, 257/17088), (73/80, 509/42720),
    (733000000000000000000001/801000000000000000000000,
     16999999999999999999999/1602000000000000000000000)]

def rayAbsoluteLevel (i : Fin 4) : ℚ :=
  rayRow.tau * ((rayAbsoluteGeometry i).1 + 2 * (rayAbsoluteGeometry i).2)

theorem rayAbsoluteLevels : ∀ i : Fin 4, rayAbsoluteLevel i = 1/2 := by decide +kernel

private theorem gramFactor_le_left (a b g e : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hg : 0 < g) (he : 0 ≤ e) (hcap : e ≤ g*a) :
    b/(g*b+e)^2 ≤ a/(g*a+e)^2 := by
  have hb := ha.trans_le hab
  have hgb := mul_le_mul_of_nonneg_left hab hg.le
  have he2 : e*e ≤ (g*a)*(g*b) :=
    mul_le_mul hcap (hcap.trans hgb) he (mul_nonneg hg.le ha.le)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr he2)]

/-- Normalized modulus-square fee before freezing L. The reduced intercept
is fixed once at L₀, including when v=t₁ and the exponential factor is one. -/
noncomputable def absoluteFee (τ T t₁ v g d K L₀ L : ℝ) : ℝ :=
  let e := min d (g*(τ*L₀))
  (K^2/2) * ((τ*L)/(g*(τ*L)+e)^2) * Real.exp ((T-1/2-τ*(t₁-v))*L)

theorem absoluteFee_le_left (τ T t₁ v g d K L₀ L : ℝ)
    (hτ : 0 < τ) (hT : T ≤ 1/2) (hv : v ≤ t₁) (hg : 0 < g)
    (hd : 0 ≤ d) (h₀ : 0 < L₀) (hL : L₀ ≤ L) :
    absoluteFee τ T t₁ v g d K L₀ L ≤ absoluteFee τ T t₁ v g d K L₀ L₀ := by
  let e := min d (g*(τ*L₀))
  have ha : 0 < τ*L₀ := mul_pos hτ h₀
  have he : 0 ≤ e := le_min hd (mul_pos hg ha).le
  have hgram := gramFactor_le_left (τ*L₀) (τ*L) g e ha
    (mul_le_mul_of_nonneg_left hL hτ.le) hg he (min_le_right ..)
  have hcoef : T-1/2-τ*(t₁-v) ≤ 0 :=
    sub_nonpos.mpr ((sub_nonpos.mpr hT).trans (mul_nonneg hτ.le (sub_nonneg.mpr hv)))
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hL hcoef)
  unfold absoluteFee
  apply mul_le_mul (mul_le_mul_of_nonneg_left hgram (by positivity)) hexp (Real.exp_pos _).le
  positivity

/-- The factor at every L≥950 is paid at the left endpoint of the
selected S5 ray for all four blocks and every right fine endpoint v≤t₁. -/
theorem rayAbsoluteFee_le (i : Fin 4) (v g d K L : ℝ)
    (hv : v ≤ ((rayAbsoluteGeometry i).1 : ℝ)) (hg : 0 < g) (hd : 0 ≤ d)
    (hL : 950 ≤ L) :
    absoluteFee rayRow.tau (rayAbsoluteLevel i) (rayAbsoluteGeometry i).1 v g d K 950 L ≤
      absoluteFee rayRow.tau (rayAbsoluteLevel i) (rayAbsoluteGeometry i).1 v g d K 950 950 := by
  apply absoluteFee_le_left _ _ _ _ _ _ _ _ _ _ _ hv hg hd (by norm_num) hL
  · change 0 < (((267/500 : ℚ) : ℝ))
    norm_num
  · rw [rayAbsoluteLevels i]
    norm_num

#print axioms rayAbsoluteLevels
#print axioms absoluteFee_le_left
#print axioms rayAbsoluteFee_le

end LegendreP2.Proofs.G28
