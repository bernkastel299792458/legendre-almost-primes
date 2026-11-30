import LegendreP2.Proofs.G28.AnalyticTight

/-! S7 EXTENSION_PROOF §V. A finite diameter certificate on a hard
quotient window. A count of c in w consecutive integers may use both the
lower bound on the real length and the bound w-1 on that same length. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton LegendreP2.Interval

structure ShortCert where
  modulus : ℕ
  first : ℕ
  last : ℕ
  lower : ℚ
  caps : List ℕ

def ShortCert.Geom (a : ShortCert) (s : AbelStep) : Prop :=
  0 < a.modulus ∧ (a.modulus ≤ 2310 ∨ a.modulus ∣ 9699690) ∧
  a.first ≤ a.last ∧ a.first ≤ a.lower ∧
  a.caps.length = a.last-a.first+1 ∧ 83/100 ≤ s.lo ∧ s.lo ≤ s.hi ∧
  s.hi ≤ tightRow.U ∧ 0 ≤ s.height ∧
  a.lower ≤ 2*(expPoint 32 (339*(1/2 - (13/25)*s.hi))).lo ∧
  2*(expPoint 32 (340*(1/2 - (13/25)*s.lo))).hi ≤ a.last

instance (a : ShortCert) (s : AbelStep) : Decidable (a.Geom s) := by
  unfold ShortCert.Geom; infer_instance

def ShortCert.Counts (a : ShortCert) : Prop :=
  ∀ i : Fin a.caps.length, ∀ j : Fin a.modulus,
    wheelCount a.modulus j (a.first+i) ≤ a.caps[i]

def ShortCert.Fees (a : ShortCert) (s : AbelStep) : Prop :=
  ∀ i : Fin a.caps.length, (a.caps[i] : ℚ)*(tightRow.U-s.lo)*(13/25*340) ≤
    s.height * max a.lower ((a.first + i : ℕ) - 1 : ℚ)

instance (a : ShortCert) : Decidable a.Counts := by unfold ShortCert.Counts; infer_instance
instance (a : ShortCert) (s : AbelStep) : Decidable (a.Fees s) := by
  unfold ShortCert.Fees; infer_instance

private def hit (M x : ℕ) : ℕ := if x.Coprime M then 1 else 0

private theorem count_as_sum (M start w : ℕ) :
    wheelCount M start w = ∑ i ∈ Finset.range w, hit M (start+i) := by
  simp [wheelCount,hit]

private theorem slide (M start w : ℕ) :
    wheelCount M (start+1) w =
      (wheelCount M start w + hit M (start+w)) - hit M start := by
  have h₁ := Finset.sum_range_succ (fun i => hit M (start+i)) w
  have h₂ := Finset.sum_range_succ' (fun i => hit M (start+i)) w
  rw [count_as_sum, count_as_sum]
  simp only [Nat.add_zero] at h₂
  have eq : (∑ i ∈ Finset.range w, hit M (start+(i+1))) =
      ∑ i ∈ Finset.range w, hit M (start+1+i) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega
  rw [eq] at h₂
  omega

/-- Slide one full-width window around a period; only the departing and
arriving residue tests change. -/
def wheelScan (M w cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d+1, start, count => decide (count ≤ cap) &&
      wheelScan M w cap d (start+1) (count + hit M (start+w) - hit M start)

private theorem scan_sound (M w cap d start : ℕ)
    (h : wheelScan M w cap d start (wheelCount M start w) = true) :
    ∀ i < d, wheelCount M (start+i) w ≤ cap := by
  induction d generalizing start with
  | zero => simp
  | succ d ih =>
    simp only [wheelScan, Bool.and_eq_true, decide_eq_true_eq, ← slide] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa only [show start+(i+1) = start+1+i by omega] using
        ih (start+1) h.2 i (Nat.lt_of_succ_lt_succ hi)

def ShortCert.scanOK (a : ShortCert) : Prop :=
  ∀ i : Fin a.caps.length, wheelScan a.modulus (a.first+i) a.caps[i] a.modulus 0
    (wheelCount a.modulus 0 (a.first+i)) = true

instance (a : ShortCert) : Decidable a.scanOK := by unfold ShortCert.scanOK; infer_instance

theorem ShortCert.counts_of_scan (a : ShortCert) (h : a.scanOK) : a.Counts := by
  intro i j
  simpa using scan_sound _ _ _ _ 0 (h i) j j.isLt

private theorem wheel_period_mono {M w w' : ℕ} (start : ℕ) (hw : w ≤ w') :
    wheelCount M start w ≤ wheelCount M (start%M) w' := by
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk,hc⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hw), ?_⟩
  have eq (u : ℕ) : u.Coprime M ↔ (u%M).Coprime M := by
    unfold Nat.Coprime; rw [Nat.gcd_comm u M, Nat.gcd_rec M u]
  rw [eq _, Nat.mod_add_mod]
  exact (eq _).mp hc

private theorem window_width {q n : ℕ} (hq : 0 < q) :
    (((n^2+2*n)/q-n^2/q : ℕ) : ℝ) - 1 ≤ 2*(n : ℝ)/q := by
  have h₁ := Nat.lt_div_mul_add (a := n^2) hq
  have h₂ := Nat.div_mul_le_self (n^2+2*n) q
  have h : ((n^2+2*n)/q-n^2/q)*q ≤ 2*n+q := by rw [Nat.sub_mul]; omega
  have h' : (((n^2+2*n)/q-n^2/q : ℕ) : ℝ)*q ≤ 2*(n:ℝ)+q := by exact_mod_cast h
  rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
  linarith only [h']

theorem shortCell_price (s : AbelStep) (a : ShortCert) (hG : a.Geom s)
    (hC : a.Counts) (hF : a.Fees s) :
    OnRow tightRow (fun n => OuterKernel.pointwise.paysStep tightRow n s) := by
  intro n hn hc q hq hstart
  obtain ⟨hM, hMmax, hfl, hflower, hlen, hslo, hss, hshi, hfee, hexpLo, hexpHi⟩ := hG
  let L := logX n
  let ell := (13/25:ℝ)*L
  let k := tightRow.kernel n
  let H := 2*(n : ℝ)/q
  have hL : (339:ℝ) ≤ L := by
    have h := hc.1
    rw [show tightRow.lo = 339 by decide +kernel] at h
    exact_mod_cast h
  have hR : L ≤ (340:ℝ) := by exact_mod_cast (hc.2 340 (by decide +kernel))
  have hE : 0 < ell := by dsimp [ell]; linarith only [hL]
  have hEm : ell ≤ 13/25*340 := by dsimp [ell]; linarith only [hR]
  have heD : k.D = Real.exp ell := by
    change Real.exp ((tightRow.tau:ℝ)*L) = _
    rw [show tightRow.tau = 13/25 by decide +kernel]; push_cast; rfl
  have hD : 1 < k.D := heD ▸ Real.one_lt_exp_iff.mpr hE
  have hDlog : Real.log k.D = ell := by rw [heD, Real.log_exp]
  have hqm := Nat.mem_primesBelow.mp hq
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hqm.2.pos
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hstop : (q:ℝ) < tightRow.cut n s.hi := Nat.lt_ceil.mp hqm.1
  have lc (t : ℚ) : Real.log (tightRow.cut n t) = ell*t := by
    rw [BandRow.cut, Real.log_rpow (lt_trans zero_lt_one hD), hDlog, mul_comm]
  have hlo : Real.log (tightRow.cut n s.lo) ≤ Real.log q :=
    Real.log_le_log (Real.rpow_pos_of_pos (lt_trans zero_lt_one hD) _) hstart
  have hhi := Real.log_lt_log hqr hstop
  rw [lc] at hlo hhi
  have hlogn : L = 2*Real.log n := by simp [L, logX, Real.log_pow]
  have htrans : 2 * Real.exp (Real.log n - Real.log q) = H := by
    rw [Real.exp_sub, Real.exp_log hnr, Real.exp_log hqr]; dsimp [H]; ring
  have gap (t : ℚ) (ht : t ≤ tightRow.U) : 0 ≤ (1/2 : ℝ) - (13/25)*(t:ℝ) := by
    have h : (13/25:ℚ)*t ≤ 1/2 := (mul_le_mul_of_nonneg_left ht (by norm_num)).trans
      (by decide +kernel)
    have hr := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hr
    linarith only [hr]
  have lowgap := mul_le_mul_of_nonneg_right hL (gap s.hi hshi)
  have highgap := mul_le_mul_of_nonneg_right hR (gap s.lo (hss.trans hshi))
  have toLow : 339*(1/2-(13/25)*(s.hi:ℝ)) ≤ Real.log n - Real.log q := by
    dsimp [ell] at hhi
    linarith only [lowgap, hhi, hlogn]
  have toHigh : Real.log n - Real.log q ≤ 340*(1/2-(13/25)*(s.lo:ℝ)) := by
    dsimp [ell] at hlo
    linarith only [highgap, hlo, hlogn]
  have hlow : (a.lower:ℝ) ≤ H := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hexpLo
    have e := (expPoint_sound 32 (339*(1/2-(13/25)*s.hi))).1
    push_cast at h e
    rw [← htrans]
    linarith only [h, e, Real.exp_le_exp.mpr toLow]
  have hhigh : H ≤ a.last := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hexpHi
    have e := (expPoint_sound 32 (340*(1/2-(13/25)*s.lo))).2
    push_cast at h e
    rw [← htrans]
    linarith only [h, e, Real.exp_le_exp.mpr toHigh]
  let w := (n^2+2*n)/q - n^2/q
  have hw : w ≤ a.last := by
    have hh : 2*n ≤ a.last*q := by exact_mod_cast ((div_le_iff₀ hqr).mp hhigh)
    have hadd := Nat.div_le_div_right (Nat.add_le_add_left hh (n^2)) (c:=q)
    rw [Nat.add_mul_div_right _ _ hqm.2.pos] at hadd
    dsimp [w]; omega
  let w' := max w a.first
  have hw'w : w ≤ w' := le_max_left _ _
  have hw'f : a.first ≤ w' := le_max_right _ _
  have hw'l : w' ≤ a.last := max_le hw hfl
  let i : Fin a.caps.length := ⟨w'-a.first, by omega⟩
  have hw'i : a.first+i.val = w' := by dsimp [i]; omega
  have hmH : max (a.lower:ℝ) ((w':ℝ)-1) ≤ H := by
    refine max_le hlow ?_
    have hf := ((Rat.cast_le (K:=ℝ)).mpr hflower)
    push_cast at hf
    change (max w a.first : ℕ) - (1 : ℝ) ≤ H
    rw [Nat.cast_max, ← max_sub_sub_right]
    exact max_le (window_width hqm.2.pos) (by linarith only [hf, hlow])
  have wc := (wheel_period_mono (M:=a.modulus) (n^2/q+1) hw'w).trans
    (by simpa only [hw'i] using hC i ⟨(n^2/q+1)%a.modulus, Nat.mod_lt _ hM⟩)
  have hzq : k.z ≤ q := by
    apply le_trans _ hstart
    apply Real.rpow_le_rpow_of_exponent_le hD.le
    exact (Rat.cast_le (K:=ℝ)).mpr ((by decide +kernel : tightRow.a ≤ 83/100).trans hslo)
  have hz : (2310:ℝ) < k.z := by
    have h : Real.log k.z = ell*((7:ℝ)/100) := by
      change Real.log (tightRow.cut n tightRow.a) = _
      rw [lc, show tightRow.a = 7/100 by decide +kernel]; push_cast; rfl
    have e : (2310:ℝ) < Real.exp 8 := by interval_cert 32 10
    have hh : (8:ℝ) < ell*(7/100) := by dsimp [ell]; linarith only [hL]
    have e' := e.trans (Real.exp_lt_exp.mpr hh)
    rwa [← h, Real.exp_log (show 0 < k.z from Real.rpow_pos_of_pos (lt_trans zero_lt_one hD) _)] at e'
  have hsmall (p : ℕ) (hprime : p.Prime) (hp : p ∣ a.modulus) : (p:ℝ) < k.z := by
    apply lt_of_le_of_lt _ hz
    apply Nat.cast_le.mpr
    rcases hMmax with h | h
    · exact (Nat.le_of_dvd hM hp).trans h
    · have bounds : ∀ d ∈ (9699690 : ℕ).primeFactors, d ≤ 2310 := by decide +kernel
      exact bounds _ (hprime.mem_primeFactors (hp.trans h) (by decide))
  have actual := outerCharge_le_wheelCount tightRow n q a.modulus hD (by decide +kernel)
    hqm.2.pos hzq hsmall
  let t := Real.log q / ell
  have ht : (s.lo:ℝ) ≤ t := (le_div_iff₀ hE).mpr (by simpa [mul_comm] using hlo)
  have h83 := (Rat.cast_le (K:=ℝ)).mpr hslo
  push_cast at h83
  have ht83 := h83.trans ht
  have hU := (Rat.cast_le (K:=ℝ)).mpr (show (94/100:ℚ) ≤ tightRow.U by decide +kernel)
  have hW := (Rat.cast_le (K:=ℝ)).mpr (show tightRow.U - tightRow.V ≤ 1 by decide +kernel)
  push_cast at hU hW
  have hcurve : (1:ℝ) ≤ 9*(k.U-1/3)*t^2 := by
    have hU' : (94/100:ℝ) ≤ k.U := hU
    calc
      _ ≤ 9*((94:ℝ)/100-1/3)*(83/100)^2 := by norm_num
      _ ≤ _ := by gcongr; linarith only [hU']
  let C := k.W-k.w q
  have hCpos : 0 ≤ C := sub_nonneg.mpr (min_le_left _ _)
  have hgap : 0 ≤ (tightRow.U:ℝ)-s.lo := sub_nonneg.mpr ((Rat.cast_le (K:=ℝ)).mpr (hss.trans hshi))
  have hCbound : C ≤ (tightRow.U:ℝ) - s.lo := by
    apply sub_le_comm.mp
    have hcurve1 : k.curve = 1 := by
      change (tightRow.curve:ℝ) = 1
      rw [show tightRow.curve = 1 by decide +kernel, Rat.cast_one]
    change k.W - (↑tightRow.U - ↑s.lo) ≤ min k.W
      (min (Real.log q / Real.log k.D-k.V) (k.curve*9*(k.U-1/3)*(Real.log q/Real.log k.D)^2))
    rw [hDlog, hcurve1, one_mul]
    change k.W - (↑tightRow.U - ↑s.lo) ≤ min k.W (min (t-k.V) (9*(k.U-1/3)*t^2))
    have hW' : k.W ≤ 1 := hW
    refine le_min (by linarith only [hgap]) (le_min ?_ (by linarith only [hgap, hcurve,hW']))
    change (tightRow.U:ℝ) - k.V - ((tightRow.U:ℝ) - s.lo) ≤ t-k.V
    linarith only [ht]
  have paid := (Rat.cast_le (K:=ℝ)).mpr (hF i)
  push_cast at paid
  have hw'R : (a.first:ℝ)+(i.val:ℝ) = w' := by exact_mod_cast hw'i
  rw [hw'R] at paid
  have hfeepos : 0 ≤ (s.height:ℝ) := by exact_mod_cast hfee
  have hcost : outerCharge tightRow n q ≤ (a.caps[i]:ℝ)*((tightRow.U:ℝ)-s.lo) :=
    (actual.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr wc) hCpos)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCbound (by positivity))
  have finish : outerCharge tightRow n q * ell ≤ (s.height:ℝ)*H :=
    (mul_le_mul_of_nonneg_right hcost hE.le).trans <|
      (mul_le_mul_of_nonneg_left hEm (mul_nonneg (by positivity) hgap)).trans <|
      paid.trans (mul_le_mul_of_nonneg_left hmH hfeepos)
  change outerCharge tightRow n q ≤ tightRow.unitMass n * s.height / q + 0
  rw [add_zero]
  rw [← le_div_iff₀ hE] at finish
  have unit : tightRow.unitMass n = (2*n)/ell := by
    unfold BandRow.unitMass
    rw [show tightRow.delta = 0 by decide +kernel, show tightRow.tau = 13/25 by decide +kernel]
    push_cast; simp [ell,L]
  rw [unit]
  convert finish using 1; dsimp [H]; ring

#print axioms ShortCert.counts_of_scan
#print axioms shortCell_price
end LegendreP2.Proofs.G28
