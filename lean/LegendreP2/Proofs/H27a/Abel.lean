import LegendreP2.Proofs.H27a.PrimeAxis
import LegendreP2.Proofs.H27a.KnotBudget

/-! S8 §3 and S7 §4. Lower-price checker on a half-open prime axis. Charge
each internal knot once at the jump of its height. Round down locally to
bound the size of the exact rational sum for large rows. -/
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def down (x : ℚ) : ℚ := (⌊x*10^15⌋ : ℤ)/(10^15:ℚ)

theorem down_le (x : ℚ) : down x ≤ x :=
  (div_le_iff₀ (by norm_num : (0:ℚ) < 10^15)).mpr (Int.floor_le _)

def abelLower (e a prev : ℚ) : List PrimeCell → ℚ
  | [] => down (-|prev| * knotErr (a*e))
  | c :: cs => down (c.height*(2*(c.hi-a)/(c.hi+a)) - |prev-c.height| * knotErr (a*e))
      + abelLower e c.hi c.height cs

theorem logLower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2*(b-a)/(b+a) ≤ Real.log b - Real.log a := by
  let x := (b-a)/(b+a)
  have hd : 0 < b+a := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab.le) hd.le
  have hx1 : x < 1 := (div_lt_one hd).mpr (by linarith)
  have ratio : (1+x)/(1-x) = b/a := by dsimp [x]; field_simp [ha.ne', hd.ne']; ring
  have h := Real.sum_range_le_log_div hx hx1 1
  rw [ratio,Real.log_div (ha.trans hab).ne' ha.ne'] at h
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero,
    mul_zero, zero_add, div_one] at h
  change 2*(b-a)/(b+a) ≤ _
  dsimp [x] at h
  rw [mul_div_assoc]
  linarith

private theorem errorLower {x u : ℝ} (v : ℚ) (he : |x| ≤ u) :
    -((|v|:ℚ):ℝ)*u ≤ (v:ℝ)*x := by
  rw [Rat.cast_abs,neg_mul]
  have m := mul_le_mul_of_nonneg_left he (abs_nonneg (v:ℝ))
  rw [← abs_mul] at m
  exact (neg_le_neg m).trans (neg_abs_le _)

theorem abelLower_sound (H : ℚ → ℝ) (M : ℝ) {e lo : ℚ}
    (herr : ∀ a : ℚ, lo ≤ a → |H a - Real.log (a:ℝ) - M| ≤ (knotErr (a*e):ℝ))
    {a b : ℚ} (prev : ℚ) (cs : List PrimeCell) (hlo : lo ≤ a) (ha : 0 < a) (hf : Fits a b cs = true) :
    (abelLower e a prev cs:ℝ) ≤ prefixSum H a cs + (prev:ℝ)*(H a-Real.log (a:ℝ)-M) := by
  induction cs generalizing a prev with
  | nil =>
    have h := (Rat.cast_le (K:=ℝ)).mpr (down_le (-|prev| * knotErr (a*e)))
    simp only [abelLower,prefixSum,zero_add]
    exact h.trans (by simpa only [Rat.cast_mul,Rat.cast_neg] using errorLower prev (herr a hlo))
  | cons c cs ih =>
    obtain ⟨⟨hg,hw⟩,hr⟩ : (a < c.hi ∧ 0 ≤ c.height) ∧ Fits c.hi b cs = true := by simpa [Fits] using hf
    have tail := ih c.height (hlo.trans hg.le) (ha.trans hg) hr
    have err := errorLower (prev-c.height) (herr a hlo)
    rw [Rat.cast_sub] at err
    have ll := logLower (Rat.cast_pos.mpr ha) (Rat.cast_lt.mpr hg)
    have area := mul_le_mul_of_nonneg_left ll ((Rat.cast_nonneg (K:=ℝ)).mpr hw)
    have rd := (Rat.cast_le (K:=ℝ)).mpr (down_le
      (c.height*(2*(c.hi-a)/(c.hi+a))- |prev-c.height| * knotErr (a*e)))
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at rd
    simp only [abelLower,prefixSum,Rat.cast_add]
    linarith only [tail,err,area,rd]

theorem markedColumn (pe : LegendreInputs.PrimeEstimates) (r : BandRow) (p : PositiveReceipt)
    (cs : List PrimeCell) (hadm : r.Admissible) (ha : 9/2 ≤ r.a*(r.tau*r.lo))
    (hf : Fits r.a r.b cs = true) (hprice : p.marked ≤ abelLower (r.tau*r.lo) r.a 0 cs)
    (haxis : OnRow r (fun n => AxisLower r n r.a cs)) : MarkedJob r p := by
  intro n hn hc
  let e := r.tau*r.lo
  let ell := (r.tau:ℝ)*logX n
  let M := Real.log ell + LegendreInputs.mertensConstant
  let H (a : ℚ) := LegendreInputs.Hleft (r.cut n a)
  have er := mul_pos hadm.2.1 hadm.1
  have epos : 0 < (e:ℝ) := Rat.cast_pos.mpr er
  have inc : (e:ℝ) ≤ ell := by
    dsimp [e,ell]; rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr hadm.2.1.le)
  have ellpos := epos.trans_le inc
  have hapos := hadm.2.2.2.2.2.2.1.trans hadm.2.2.2.2.2.2.2.1
  have herr (a : ℚ) (hl : r.a ≤ a) : |H a-Real.log (a:ℝ)-M| ≤ (knotErr (a*e):ℝ) := by
    have ar := Rat.cast_pos (K:=ℝ) |>.mpr (hapos.trans_le hl)
    have hcut := cut_exp r n a
    have hlog : Real.log (r.cut n a) = (a:ℝ)*ell := by rw [hcut,Real.log_exp]
    have tier := knotErr_sound pe (ha.trans (mul_le_mul_of_nonneg_right hl er.le))
      (hcut ▸ Real.exp_pos _) (z:=r.cut n a) (by
        rw [hlog,Rat.cast_mul]; exact mul_le_mul_of_nonneg_left inc ar.le)
    rw [LegendreInputs.center,hlog,Real.log_mul ar.ne' ellpos.ne'] at tier
    simpa only [H,M,sub_sub,add_assoc] using tier
  have val := abelLower_sound H M herr 0 cs le_rfl hapos hf
  simp only [Rat.cast_zero,zero_mul,add_zero] at val
  have hmass : 0 ≤ r.unitMass n := by
    change 0 ≤ (1-(r.delta:ℝ))*(2*n)/ell
    have hd : (r.delta:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hadm.2.2.2.2.1
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) ellpos.le
  rw [markedAxis_total]
  exact (mul_le_mul_of_nonneg_left (((Rat.cast_le (K:=ℝ)).mpr hprice).trans val) hmass).trans
    (axisLower_sum r n ellpos r.a r.b cs hf (haxis n hn hc))

end LegendreP2.Proofs.H27a
