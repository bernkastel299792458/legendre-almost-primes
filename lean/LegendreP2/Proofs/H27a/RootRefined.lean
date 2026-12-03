import LegendreP2.Proofs.H27a.RootSupport
import LegendreP2.Proofs.H27a.MarkedQuotient
import LegendreP2.Proofs.H27a.EulerLower
import LegendreP2.Proofs.G27.Middle

/-! S7 EXTENSION_PROOF §4, S8 SMOOTH_PROOF. Direct lower tree at the
actual root cutoff. A row selects a sieve level, a Rosser loss budget and
a uniform smooth-modulus density for the same tree. -/

noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

private theorem logCap : -(2271/1000:ℝ) ≤ Real.log 0.10331 := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have hE := G27.badExpLower_sound (2271/1000)
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat] at hE
  apply le_trans _ hE
  have h := (Rat.cast_le (K:=ℝ)).mpr (show (10331/100000 : ℚ)⁻¹ ≤ G27.badExpLower (2271/1000) by decide +kernel)
  norm_num only [Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

/-- A level given by a power of x can lie on either side of x^(1/2). -/
def gapAt (T lo stop : ℚ) : ℚ := (1/2-T)*(if T ≤ 1/2 then lo else stop)

def RootCellCheck (r : BandRow) (p : PositiveReceipt) (lo stop T loss v c : ℚ) : Prop :=
  let t := r.tau*r.b*lo
  let A := 1/badExpLower (gapAt T lo stop)
  let K := (10331/100000)*c
  let amp := if r.delta = 0 then 1 else min 1 ((10331/100000)*A/(4*r.delta))
  0 < lo ∧ 0 < r.tau ∧ 0 < r.b ∧ 0 ≤ r.U-r.V ∧
    0 ≤ r.delta ∧ r.delta ≤ 1/2 ∧ 0 < T ∧ 7 ≤ t ∧
    463181 < badExpLower t ∧ 100 ≤ badExpLower (T*lo) ∧
    0 < badExpLower (gapAt T lo stop) ∧ 2 ≤ T/(r.tau*r.b) ∧ loss ≤ 1 ∧
    0 ≤ c ∧ v ≤ T*lo-2271/1000 ∧
    p.root + (r.U-r.V)*(r.tau*stop)/(2*(1-r.delta))*(K*A*amp) ≤
      (r.U-r.V)*eulerLoSharp t*(1-loss)/(2*r.b)

instance (r : BandRow) (p : PositiveReceipt) (lo stop T loss v c : ℚ) :
    Decidable (RootCellCheck r p lo stop T loss v c) := by unfold RootCellCheck; infer_instance

private theorem capAmplitude (n : ℕ) {δ Y A : ℝ} (hn : 0 < (n:ℝ)) (hd : 0 ≤ δ)
    (hY : Y ≤ n*A) :
    modulusAmplitude n 1 δ (0.10331*Y) ≤
    (if δ = 0 then 1 else min 1 (0.10331*A/(4*δ))) := by
  unfold modulusAmplitude
  split_ifs with h
  · exact le_rfl
  · apply min_le_min_left
    push_cast
    have dd : 0 < δ := lt_of_le_of_ne hd (Ne.symm h)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hY dd.le]

theorem rootCell_sound (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (sq : SelbergAPI) (r : BandRow) (p : PositiveReceipt) (lo stop T loss v c : ℚ)
    (h : RootCellCheck r p lo stop T loss v c)
    (counts : ∀ z : ℝ, 2 ≤ z → Real.log z ≤ ((r.tau*r.b*stop:ℚ):ℝ) → CountAt z v c)
    (prices : ∀ j, layerSum .lower (100027/100000) ((T/(r.tau*r.b):ℚ):ℝ) j ≤ (loss:ℝ))
    (n : ℕ) (hn : 0 < n) (hloL : (lo:ℝ) ≤ logX n) (hhiL : logX n ≤ (stop:ℝ)) :
    r.unitMass n * p.root ≤ rootTotal r n := by
  obtain ⟨hlo,hτ,hb,hw,hd0,hd1,hT,ht,hcut,hY,hA,hr,hl,c0,vlim,hpay⟩ := h
  let L := logX n
  let z := (r.kernel n).Z
  let Y := Real.exp ((T:ℝ)*L)
  let a := r.tau*r.b
  let w := r.U-r.V
  let t := a*lo
  let s := a*stop
  let q := T/a
  let A := 1/badExpLower (gapAt T lo stop)
  let K := (10331/100000:ℚ)*c
  let amp : ℚ := if r.delta = 0 then 1 else min 1 ((10331/100000)*A/(4*r.delta))
  have H₀ : (lo:ℝ) ≤ L := hloL
  have H₁ : L ≤ (stop:ℝ) := hhiL
  have hL : 0 < L := (Rat.cast_pos.mpr hlo).trans_le H₀
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 < a := mul_pos hτ hb
  have har : (0:ℝ) < (a:ℝ) := Rat.cast_pos.mpr ha
  have zEq : z = Real.exp ((a:ℝ)*L) := by
    change Real.exp ((r.tau:ℝ)*L) ^ (r.b:ℝ) = _
    rw [← Real.exp_mul]
    dsimp only [a]
    push_cast
    ring_nf
  have zpos : 0 < z := zEq ▸ Real.exp_pos _
  have zlog : Real.log z = (a:ℝ)*L := by rw [zEq,Real.log_exp]
  have Ylog : Real.log Y = (T:ℝ)*L := Real.log_exp _
  have Ypos : 0 < Y := Real.exp_pos _
  have loZ : (t:ℝ) ≤ Real.log z := by
    rw [zlog, show (t:ℝ) = (a:ℝ)*(lo:ℝ) by simp [t]]
    exact mul_le_mul_of_nonneg_left H₀ har.le
  have hiZ : Real.log z ≤ (s:ℝ) := by
    rw [zlog, show (s:ℝ) = (a:ℝ)*(stop:ℝ) by simp [s]]
    exact mul_le_mul_of_nonneg_left H₁ har.le
  have eZ := (badExpLower_sound t).trans ((Real.exp_le_exp.mpr loZ).trans_eq (Real.exp_log zpos))
  have zcut : 463181 < z := (show (463181:ℝ) < (badExpLower t:ℝ) by exact_mod_cast hcut).trans_le eZ
  have lowY : ((T*lo:ℚ):ℝ) ≤ (T:ℝ)*L := by
    rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_left H₀ (Rat.cast_nonneg.mpr hT.le)
  have bigY : 100 ≤ Y := (show (100:ℝ) ≤ (badExpLower (T*lo):ℝ) by exact_mod_cast hY).trans
    ((badExpLower_sound (T*lo)).trans (Real.exp_le_exp.mpr lowY))
  have count := counts z (by linarith) hiZ
  have caplog : (v:ℝ) ≤ Real.log (0.10331*Y) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr vlim
    rw [Real.log_mul (by norm_num) Ypos.ne', Ylog]
    push_cast at hh lowY
    linarith only [hh,lowY,logCap]
  have paidCount : roughModuliCount z (0.10331*Y) ≤ (K:ℝ)*Y := by
    apply (count _ (by positivity) caplog).trans_eq
    dsimp only [K]; push_cast; ring
  have nexp : Real.exp (L/2) = n := by
    dsimp [L,logX]
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log hnr]
  have gap : (gapAt T lo stop:ℝ) ≤ L/2-(T:ℝ)*L := by
    unfold gapAt
    split_ifs with le
    · have h := mul_le_mul_of_nonneg_left H₀ ((Rat.cast_nonneg (K:=ℝ)).mpr (sub_nonneg.mpr le))
      push_cast at h ⊢
      linarith only [h]
    · have h := mul_le_mul_of_nonpos_left H₁ ((Rat.cast_nonpos (K:=ℝ)).mpr (sub_nonpos.mpr (le_of_not_ge le)))
      push_cast at h ⊢
      linarith only [h]
  have level : Y ≤ n*(A:ℝ) := by
    have hh := (badExpLower_sound (gapAt T lo stop)).trans (Real.exp_le_exp.mpr gap)
    rw [Real.exp_sub,nexp] at hh
    dsimp only [A]; rw [Rat.cast_div,Rat.cast_one,mul_one_div]
    apply (le_div_iff₀ (Rat.cast_pos.mpr hA)).mpr
    simpa only [mul_comm] using (le_div_iff₀ Ypos).mp hh
  have ampl : modulusAmplitude n 1 r.delta (0.10331*Y) ≤ (amp:ℝ) := by
    convert capAmplitude n hnr (Rat.cast_nonneg.mpr hd0) level using 1
    by_cases d : r.delta=0 <;> simp [amp,d] <;> norm_num
  have dhalf : (r.delta:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hd1
  have price' := markedQuotientLower pe rs sq n 1 hn (by decide) r.delta z Y (eulerLoSharp t)
    q loss A amp K ⟨Rat.cast_nonneg.mpr hd0,dhalf⟩ zcut bigY
    (by exact_mod_cast hr) (by rw [Ylog,zlog]; dsimp [q]; push_cast; field_simp [har.ne'])
    (eulerLowerSharp pe rs ht zcut.le loZ)
    (by exact_mod_cast hl) prices (Rat.cast_nonneg.mpr (by dsimp [K]; positivity))
    paidCount (by simpa using level) ampl
  have wa : (r.kernel n).W = (w:ℝ) := by simp [w, BandRow.kernel, Greaves.W]
  have rid : rootTotal r n = (w:ℝ) * quotientSift n r.delta 1 z := by
    simp [rootTotal, quotientSift, weightedTotal, wa, z,Finset.mul_sum,mul_left_comm]
  rw [rid]
  simp only [Nat.cast_one,one_mul,zlog] at price'
  apply le_trans _ (mul_le_mul_of_nonneg_left price' (Rat.cast_nonneg.mpr hw))
  have hδr : (0:ℝ) < 1-(r.delta:ℝ) := by
    linarith only [dhalf]
  have hτr : (0:ℝ) < (r.tau:ℝ) := Rat.cast_pos.mpr hτ
  have hbr : (0:ℝ) < (r.b:ℝ) := Rat.cast_pos.mpr hb
  have Ka : 0 ≤ K*A*amp := by
    have a₀ : 0 ≤ A := by dsimp [A]; positivity
    have ab : 0 ≤ amp := by
      dsimp [amp]; split_ifs
      · norm_num
      · exact le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) a₀) (mul_nonneg (by norm_num) hd0))
    dsimp [K]; positivity
  change p.root + w*(r.tau*stop)/(2*(1-r.delta))*(K*A*amp) ≤ w*eulerLoSharp t*(1-loss)/(2*r.b) at hpay
  have pay := Rat.cast_le (K := ℝ) |>.mpr hpay
  push_cast at pay
  have extra := mul_le_mul_of_nonneg_left H₁ (mul_nonneg
    (mul_nonneg (Rat.cast_nonneg.mpr hw) hτr.le) (Rat.cast_nonneg.mpr Ka))
  push_cast at extra
  unfold BandRow.unitMass
  change (1-(r.delta:ℝ))*(2*(n:ℝ))/((r.tau:ℝ)*L)*(p.root:ℝ) ≤ _
  dsimp only [a]; push_cast
  field_simp [hL.ne',hτr.ne',hbr.ne',hδr.ne'] at pay ⊢
  dsimp only [w] at pay
  push_cast at pay
  nlinarith only [pay, mul_le_mul_of_nonneg_right extra hbr.le]

end LegendreP2.Proofs.H27a
