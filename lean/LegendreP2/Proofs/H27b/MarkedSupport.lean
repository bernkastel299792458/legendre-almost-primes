import LegendreP2.Proofs.H27b.MarkedWindow
import LegendreP2.Proofs.H27b.BaseCheck

/-! S5 MAIN_S5 §§1,2. Use the 22050 wheel on the actual quotient by p and
a p-dependent admissible lower tree. The total modulus is at most x^T.
T2c controls the normalized fee uniformly from the row's left endpoint. -/
noncomputable section
namespace LegendreP2.Proofs.H27b
open LegendreP2.Skeleton LegendreP2.Proofs.G27

def markAmp (r : BandRow) (e : ℚ) : ℚ :=
  min (r.U-r.V) (min (e-r.V) (r.curve*9*(r.U-1/3)*e^2))

def absLevel (r : BandRow) : ℚ := 1/2-8/r.lo
def absRate (r : BandRow) : ℚ := r.tau*r.lo*(4319/200000)/2970

theorem markAmp_le (i : S5Index) (n p : ℕ) (hc : (s5Row i).Contains (logX n))
    (a : ℚ) (ha : 0 ≤ a) (hpr : (s5Row i).cut n a ≤ (p:ℝ))
    (hU : 1/3 ≤ (s5Row i).U) (hC : 0 ≤ (s5Row i).curve) :
    (markAmp (s5Row i) a:ℝ) ≤ ((s5Row i).kernel n).w p := by
  let r := s5Row i
  have ht : (0:ℝ) < r.tau := Rat.cast_pos.mpr (s5Frozen i).tau
  have hL : 0 < logX n := (Rat.cast_pos.mpr (s5Frozen i).lo).trans_le hc.1
  have hD : 1 < (r.kernel n).D := Real.one_lt_exp_iff.mpr (mul_pos ht hL)
  let t := Real.log p / Real.log (r.kernel n).D
  have he : (a:ℝ) ≤ t := by
    apply (le_div_iff₀ (Real.log_pos hD)).mpr
    simpa only [BandRow.cut,Real.log_rpow (zero_lt_one.trans hD)] using
      Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hD) _) hpr
  have hcU : (1/3:ℝ) ≤ (r.U:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ) |>.mpr hU)
  have hcC : (0:ℝ) ≤ r.curve := Rat.cast_nonneg.mpr hC
  change (markAmp r a:ℝ) ≤ min _ (min (t-(r.V:ℝ)) (((r.curve:ℝ)*9*((r.U:ℝ)-1/3))*t^2))
  simp only [markAmp,Rat.cast_min,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_pow]
  exact min_le_min le_rfl (min_le_min (sub_le_sub_right he _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Rat.cast_nonneg.mpr ha) he _) (mul_nonneg (mul_nonneg hcC (by norm_num)) (sub_nonneg.mpr hcU))))

def supportCheck (r : BandRow) (s : MarkedFine) : Bool :=
  let d := absLevel r-r.tau*s.hi
  let ratio := d/(r.tau*r.b)
  let w := markAmp r s.lo
  let loss := RosserPrice.price .lower ratio
  decide (0 ≤ s.lo ∧ 0 ≤ w ∧ 1/3 ≤ r.U ∧ 0 ≤ r.curve ∧ 0 < r.b ∧
    28 ≤ r.tau*r.b*r.lo ∧ 48 ≤ d*r.lo ∧ 2 ≤ ratio ∧ loss ≤ 1 ∧
    2*r.b*(markedNet s+w*absRate r) ≤ w*(11228/10000)*(1-loss))

private theorem expEight : (2970:ℝ) ≤ Real.exp 8 := by
  have h := badExpLower_sound 8
  have h₀ : (2970:ℝ) ≤ (badExpLower 8:ℝ) := by
    exact_mod_cast (show 2970 ≤ badExpLower 8 by decide +kernel)
  exact h₀.trans (by simpa using h)

theorem supportCheck_sound (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (i : S5Index) (s : MarkedFine) (ok : supportCheck (s5Row i) s = true) :
    FineMarkedSupport i s := by
  intro n hn hc p hp
  let r := s5Row i
  let L := logX n
  let T := absLevel r
  let d := T-r.tau*s.hi
  let ratio := d/(r.tau*r.b)
  let loss := RosserPrice.price .lower ratio
  let w := markAmp r s.lo
  let z := (r.kernel n).Z
  let Y := Real.exp ((d:ℝ)*L)
  obtain ⟨ha,hw,hU,hC,hb,h28,h48,hs,hloss,hpay⟩ := of_decide_eq_true ok
  have ht : (0:ℝ) < r.tau := Rat.cast_pos.mpr (s5Frozen i).tau
  have hlo : (0:ℝ) < r.lo := Rat.cast_pos.mpr (s5Frozen i).lo
  have hL : (r.lo:ℝ) ≤ L := hc.1
  have hLp := hlo.trans_le hL
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hb' : (0:ℝ) < r.b := Rat.cast_pos.mpr hb
  have hd : (0:ℝ) < d := by
    have h : (48:ℝ) ≤ (d:ℝ)*r.lo := by exact_mod_cast h48
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h) hlo.le
  have ze : z = Real.exp ((r.tau:ℝ)*r.b*L) := by
    change Real.exp ((r.tau:ℝ)*L) ^ (r.b:ℝ) = _
    rw [← Real.exp_mul]
    congr 1
    ring
  have zz : 0 < z := ze ▸ Real.exp_pos _
  have lz : Real.log z = (r.tau:ℝ)*r.b*L := by rw [ze,Real.log_exp]
  have hlog : 28 ≤ Real.log z := by
    rw [lz]
    exact (show (28:ℝ) ≤ (r.tau:ℝ)*r.b*r.lo by exact_mod_cast h28).trans
      (mul_le_mul_of_nonneg_left hL (mul_pos ht hb').le)
  have ly : 48 ≤ (d:ℝ)*L := (show (48:ℝ) ≤ (d:ℝ)*r.lo by exact_mod_cast h48).trans
    (mul_le_mul_of_nonneg_left hL hd.le)
  have Ybig : 10^12 ≤ Y := calc
    (10:ℝ)^12 ≤ 2^48 := by norm_num
    _ ≤ (Real.exp 1)^48 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ = Real.exp 48 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Y := Real.exp_le_exp.mpr ly
  have hrat : (ratio:ℝ) = (d:ℝ)/((r.tau:ℝ)*r.b) := by simp [ratio]
  have hs' : 2 ≤ (ratio:ℝ) := by exact_mod_cast hs
  have hsqrt : z ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [ze,sq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hrat,le_div_iff₀ (mul_pos ht hb')] at hs'
    nlinarith only [mul_le_mul_of_nonneg_right hs' hLp.le]
  have ratlog : Real.log Y/Real.log z = (ratio:ℝ) := by
    rw [show Real.log Y = (d:ℝ)*L from Real.log_exp _,lz,hrat]
    field_simp [ht.ne', hb'.ne', hLp.ne']
  obtain ⟨tags,cap,hdens⟩ := base_density pe rs z Y ratio loss zz hlog (by linarith only [Ybig])
    hsqrt ratlog hs' (RosserPrice.price_sound rs .lower ratio loss hs le_rfl)
    (by exact_mod_cast hloss)
  obtain ⟨hpr,hloP,hhiP⟩ := axis_mem.mp hp
  have hpp : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hW : 0 ≤ (w:ℝ) := Rat.cast_nonneg.mpr hw
  have mass : r.unitMass n = 2*n/((r.tau:ℝ)*L) := by
    simp only [BandRow.unitMass,show r.delta = 0 from (s5Frozen i).hard,Rat.cast_zero,sub_zero,one_mul,L]
  have mainP : r.unitMass n * ((markedNet s:ℝ)+(w:ℝ)*absRate r) ≤
      (w:ℝ)*((n:ℝ)*densityMain .lower (oddPrimes z) tags Y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdens hn0.le) hW)
    rw [mass,lz]
    have h := Rat.cast_le (K:=ℝ) |>.mpr hpay
    change (((2*r.b*(markedNet s+w*absRate r)):ℚ):ℝ) ≤ ((w*(11228/10000)*(1-loss):ℚ):ℝ) at h
    push_cast at h
    field_simp [ht.ne',hb'.ne',hLp.ne']
    nlinarith only [h, mul_le_mul_of_nonneg_right h hn0.le]
  have hgap : (1/2-(T:ℝ))*(r.lo:ℝ) = 8 := by
    simp only [T,absLevel,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    field_simp
    <;> ring
  have hnExp : Real.exp (L/2) = n := by
    dsimp [L,logX]
    rw [Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.exp_log hn0]
  have fee : (4319/100000)*Real.exp ((T:ℝ)*L) ≤ r.unitMass n * (absRate r:ℝ) := by
    rw [mass]
    have h := base_fee (n:=n) (T:=(T:ℝ)) (w:=1) hlo ht (by norm_num) hL
      (by rw [hgap]; norm_num) hnExp (fee:=(absRate r:ℝ))
    simp only [one_mul] at h
    apply h
    rw [show -((1/2-(T:ℝ))*r.lo) = -8 by rw [hgap],Real.exp_neg]
    simp only [absRate,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) expEight
  have pY : (p:ℝ)*Y ≤ Real.exp ((T:ℝ)*L) := by
    apply (mul_le_mul_of_nonneg_right hhiP.le (Real.exp_pos _).le).trans_eq
    change Real.exp ((r.tau:ℝ)*L)^(s.hi:ℝ)*Real.exp ((d:ℝ)*L) = _
    rw [← Real.exp_mul,← Real.exp_add]
    congr 1
    simp [d]
    <;> ring
  have hcost : (p:ℝ)*roughModuliCount z (0.10331*Y) ≤ r.unitMass n * (absRate r:ℝ) := by
    apply le_trans _ fee
    have H := mul_le_mul_of_nonneg_left (wheel_at (z:=z) Ybig) hpp.le
    nlinarith only [H,mul_le_mul_of_nonneg_left pY (by norm_num : (0:ℝ) ≤ 4319/100000)]
  have above : 2 < z := by
    linarith only [hybridThreshold.trans_le ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log zz))]
  have tree := (quotientTree_bounds rs n 0 p z tags Y above).1
  rw [quotientTree_expansion LegendreP2.Proofs.G16.residue_mass _ _ _ _ _ _ _ hn hpr.pos (by norm_num)] at tree
  norm_num only [sub_zero,one_mul,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at tree
  have error := treeLatticeError_hard .lower n p z tags Y (0.10331*Y) hn hpr.pos
    (by dsimp [Y]; positivity) cap
  have nonneg : 0 ≤ quotientSift n 0 p z := by
    unfold quotientSift weightedTotal
    apply Finset.sum_nonneg
    intro m _
    simp only [windowWeight,ite_true]
    unfold siftIndicator
    split_ifs <;> norm_num
  have weight := markAmp_le i n p hc s.lo ha hloP hU hC
  apply le_trans _ (mul_le_mul_of_nonneg_right weight nonneg)
  rw [← div_eq_mul_inv,div_le_iff₀ hpp]
  have htree := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tree hW) hpp.le
  have he := (abs_le.mp error).1
  have he' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hpp.le) hW
  have hpfee := mul_le_mul_of_nonneg_left hcost hW
  have H : (w:ℝ)*((n:ℝ)*densityMain .lower (oddPrimes z) tags Y) +
      (w:ℝ)*(treeLatticeError .lower n 0 p z tags Y*(p:ℝ)) ≤
      (w:ℝ)*quotientSift n 0 p z*(p:ℝ) := by
    apply le_trans _ htree
    apply le_of_eq
    field_simp [hpp.ne']
    <;> ring
  nlinarith only [mainP,H,he',hpfee]

end LegendreP2.Proofs.H27b
