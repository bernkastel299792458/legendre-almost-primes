import LegendreP2.Proofs.H27a.MarkedGeometry
import LegendreP2.Proofs.H27a.MarkedQuotient
import LegendreP2.Proofs.H27a.Euler
import LegendreP2.Proofs.H27a.RootSupport

/-! S8 §3, S7 §4. A data row bounds the marked quotient on a moving
half-open prime bin, including the smooth support of its actual tree. -/
noncomputable section
namespace LegendreP2.Proofs.H27a
open LegendreP2.Skeleton LegendreP2.Proofs.G27

structure MarkRow where
  stop : ℚ
  euler : ℚ
  top : ℚ

structure MarkReceipt where
  cell : PrimeCell
  s : ℚ
  loss : ℚ
  g : ℚ
  cap : ℚ
  supportLo : ℚ
  rate : ℚ

def MarkRow.Check (x : MarkRow) (r : BandRow) : Prop :=
  let t := r.b*r.tau*r.lo
  r.hi = some x.stop ∧ 0 < r.lo ∧ 0 < r.tau ∧ 0 < r.b ∧
    0 ≤ r.delta ∧ r.delta ≤ 1/2 ∧ 0 ≤ r.curve ∧ 1/3 ≤ r.U ∧
    7 ≤ t ∧ 463181 < badExpLower t ∧ x.euler ≤ eulerLo t ∧ r.b*r.tau*x.stop ≤ x.top

instance (x : MarkRow) (r : BandRow) : Decidable (x.Check r) := by
  unfold MarkRow.Check; infer_instance

def MarkReceipt.Check (c : MarkReceipt) (r : BandRow) (x : MarkRow) (a : ℚ) : Prop :=
  0 ≤ a ∧ 0 ≤ markWeight r a ∧ 2 ≤ c.s ∧ c.loss ≤ 1 ∧ 0 ≤ c.g ∧ 0 ≤ c.cap ∧
    c.g ≤ (1/2 - c.cell.hi*r.tau - c.s*r.b*r.tau)*r.lo ∧
    c.supportLo + 3 ≤ c.s*r.b*r.tau*r.lo ∧
    0 ≤ c.rate ∧
    c.cell.height ≤ markWeight r a *
      (x.euler/(2*r.b)*(1-c.loss) -
        r.tau*x.stop/(2*(1-r.delta)) * (c.rate*c.cap*markAmp r.delta c.cap))

instance (c : MarkReceipt) (r : BandRow) (x : MarkRow) (a : ℚ) : Decidable (c.Check r x a) := by
  unfold MarkReceipt.Check; infer_instance

def MarkReceipt.Fees (c : MarkReceipt) (x : MarkRow) : Prop :=
  RosserPrice.price .lower c.s ≤ c.loss ∧ 0 < badExpLower c.g ∧
    1 ≤ c.cap * badExpLower c.g ∧ (10331/100000)*supportCost x.top c.supportLo 4 ≤ c.rate

instance (c : MarkReceipt) (x : MarkRow) : Decidable (c.Fees x) := by
  unfold MarkReceipt.Fees; infer_instance

private theorem logCapLower : -(3:ℝ) ≤ Real.log 0.10331 := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  apply le_trans _ (G27.badExpLower_sound 3)
  have h := (Rat.cast_le (K:=ℝ)).mpr (show (10331/100000 : ℚ)⁻¹ ≤ G27.badExpLower 3 by decide +kernel)
  norm_num only [Rat.cast_inv,Rat.cast_div,Rat.cast_ofNat] at h
  convert h using 1 <;> norm_num

theorem markCell_sound (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI) (sq : SelbergAPI)
    (r : BandRow) (x : MarkRow) (c : MarkReceipt) (a : ℚ)
    (hr : x.Check r) (hf : c.Fees x) (ck : c.Check r x a)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n))
    (p : ℕ) (hp : p ∈ axisPrimes (r.cut n a) (r.cut n c.cell.hi)) :
    r.unitMass n * (c.cell.height:ℝ) / p ≤ (r.kernel n).w p *
      quotientSift n r.delta p (r.kernel n).Z := by
  obtain ⟨hstop,hlo,htau,hb,hd₀,hd₁,hcurve,hU,h7,hlarge,hE,hTop⟩ := hr
  obtain ⟨ha,hW,hs,hloss,hg,hA,hgap,hv,hK,hpaid⟩ := ck
  obtain ⟨hprice,hExp,hAExp,hCount⟩ := hf
  let L := logX n
  let b := (r.kernel n).Z
  let ell := (r.tau:ℝ)*L
  let Y := Real.exp ((c.s:ℝ)*((r.b:ℝ)*ell))
  let t := r.b*r.tau*r.lo
  have hL := hc.1
  have hR : L ≤ (x.stop:ℝ) := hc.2 x.stop (by simp [hstop])
  have Lpos : 0 < L := (Rat.cast_pos.mpr hlo).trans_le hL
  have tr : (0:ℝ) < (r.tau:ℝ) := Rat.cast_pos.mpr htau
  have br : (0:ℝ) < (r.b:ℝ) := Rat.cast_pos.mpr hb
  have elpos : 0 < ell := mul_pos tr Lpos
  have sr : (2:ℝ) ≤ (c.s:ℝ) := by exact_mod_cast hs
  have spos : (0:ℝ) ≤ (c.s:ℝ) := by linarith
  have bEq : b = Real.exp ((r.b:ℝ)*ell) := cut_exp r n r.b
  have logb : Real.log b = (r.b:ℝ)*ell := by rw [bEq,Real.log_exp]
  have bpos := bEq ▸ Real.exp_pos ((r.b:ℝ)*ell)
  have zl : (t:ℝ) ≤ Real.log b := by
    rw [logb]; dsimp [t,ell]; push_cast
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hL (mul_nonneg br.le tr.le)
  have zu : Real.log b ≤ (x.top:ℝ) := by
    rw [logb]
    apply le_trans _ (Rat.cast_le.mpr hTop)
    dsimp only [ell]; push_cast
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hR (mul_nonneg br.le tr.le)
  have large : 463181 < b := (show (463181:ℝ) < (badExpLower t:ℝ) by exact_mod_cast hlarge).trans_le
    ((badExpLower_sound t).trans ((Real.exp_le_exp.mpr zl).trans_eq (Real.exp_log bpos)))
  have ylog : Real.log Y = (c.s:ℝ)*Real.log b := by rw [logb]; exact Real.log_exp _
  have ypos : 0 < Y := Real.exp_pos _
  have ybig : 100 ≤ Y := by
    have h := Real.exp_le_exp.mpr (show Real.log b ≤ (c.s:ℝ)*Real.log b by
      nlinarith only [mul_nonneg (show 0 ≤ (c.s:ℝ)-1 by linarith) (Real.log_nonneg (by linarith : 1 ≤ b))])
    rw [Real.exp_log bpos, ← ylog, Real.exp_log ypos] at h
    linarith
  have low : (c.supportLo:ℝ) ≤ Real.log (0.10331*Y) := by
    rw [Real.log_mul (by norm_num) ypos.ne', ylog]
    have hv' := Rat.cast_le (K:=ℝ) |>.mpr hv
    dsimp [t] at zl
    push_cast at hv' zl
    have hu := mul_le_mul_of_nonneg_left zl spos
    linarith only [hv',hu,logCapLower]
  have top0 : 0 ≤ x.top := (Rat.cast_nonneg (K:=ℝ)).mp ((Real.log_nonneg (by linarith)).trans zu)
  obtain ⟨_,cost⟩ := supportCost_sound rs x.top c.supportLo (by linarith : 2 ≤ b) zu top0 4
  have count := cost _ (by positivity) low
  have rate := Rat.cast_le (K:=ℝ) |>.mpr hCount
  push_cast at rate
  have paidCount : roughModuliCount b (0.10331*Y) ≤ (c.rate:ℝ)*Y := by
    linarith only [count,mul_le_mul_of_nonneg_right rate ypos.le]
  have hmem := Finset.mem_filter.mp hp
  have P := (Nat.mem_primesBelow.mp hmem.1).2
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr P.pos
  have ptop := (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp hmem.1).1).le
  have level := markLevel hn hL hlo ptop hg hgap (markExpCap hExp hAExp)
  have amp := markAmp_sound hn hd₀ level
  have wlb := markWeight_le elpos hmem.2 hcurve hU ha
  have quot := markedQuotientLower pe rs sq n p hn P.pos r.delta b Y x.euler c.s c.loss
    c.cap (markAmp r.delta c.cap) c.rate ⟨Rat.cast_nonneg.mpr hd₀,by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hd₁⟩
    large ybig sr ylog ((Rat.cast_le.mpr hE).trans
      (eulerBounds pe h7 (by linarith : 2 < badExpLower t) bpos zl).1)
    (by simpa only [Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr hloss) (RosserPrice.price_sound rs .lower c.s c.loss hs hprice)
    (Rat.cast_nonneg.mpr hK) paidCount level amp
  have qpos : 0 ≤ quotientSift n r.delta p b := by
    unfold quotientSift weightedTotal
    apply Finset.sum_nonneg
    intro m _
    apply mul_nonneg
    · unfold windowWeight; split <;> positivity
    · dsimp only; unfold siftIndicator; split_ifs <;> norm_num
  apply (div_le_iff₀ pp).mpr
  have qpay := (mul_le_mul_of_nonneg_left quot (Rat.cast_nonneg.mpr hW)).trans
    (mul_le_mul_of_nonneg_right wlb (mul_nonneg pp.le qpos))
  apply le_trans _ (qpay.trans_eq (by ring))
  have hd1 : (0:ℝ) < 1-(r.delta:ℝ) := by
    have he : (r.delta:ℝ) ≤ 1/2 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hd₁
    linarith
  have amp0 : 0 ≤ markAmp r.delta c.cap := by
    unfold markAmp
    split_ifs
    · norm_num
    · exact le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg (by norm_num) hd₀))
  have hfee := Rat.cast_nonneg (K:=ℝ) |>.mpr (mul_nonneg (mul_nonneg hK hA) amp0)
  have pay := Rat.cast_le (K:=ℝ) |>.mpr hpaid
  push_cast at pay hfee
  have extra := mul_le_mul_of_nonneg_right hR
    (mul_nonneg tr.le <| mul_nonneg (Rat.cast_nonneg.mpr hW) hfee)
  rw [logb]
  change (1-(r.delta:ℝ))*(2*n)/ell*(c.cell.height:ℝ) ≤ _
  dsimp only [ell] at *
  field_simp [Lpos.ne',tr.ne',br.ne',hd1.ne'] at pay ⊢
  linarith only [pay,mul_le_mul_of_nonneg_right extra br.le]

end LegendreP2.Proofs.H27a
