import LegendreP2.Proofs.G25.SmoothedWheel
import LegendreP2.Interval.Exp

/-! S9 PROOF §5, short quotient windows. When the inner cut is z and the
translated quotient windows have length at most six and z>3, at most two
quotients survive in each shift. All estimates below apply at the actual n,q. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton Finset
noncomputable section

private theorem weight_le_one (n m : ℕ) (δ : ℝ) (hn : 0 < n) (hd : 0 < δ) :
    windowWeight n δ m ≤ 1 := by
  unfold windowWeight
  split_ifs with _ h
  · norm_num
  · apply max_le zero_le_one
    apply (div_le_one (by positivity)).mpr
    exact (sub_le_self _ (le_max_left ..)).trans (min_le_left ..)
  · norm_num

private theorem odd_four (a : ℕ) (C : ℝ) :
    (∑ v ∈ Ioc a (a+4), if 2 ∣ v then (0 : ℝ) else C) = 2*C := by
  have hs : Ioc a (a+4) = {a+1, a+2, a+3, a+4} := by
    ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
  rw [hs]
  simp only [sum_insert (show a+1 ∉ ({a+2,a+3,a+4} : Finset ℕ) by simp),
    sum_insert (show a+2 ∉ ({a+3,a+4} : Finset ℕ) by simp),
    sum_insert (show a+3 ∉ ({a+4} : Finset ℕ) by simp), sum_singleton]
  split_ifs <;> first | omega | ring

theorem short_window_charge (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hd : 0 < r.delta) (hlen : 2*n ≤ 4*q)
    (hz : 2 < (r.kernel n).z) (hcut : (r.kernel n).cut q = (r.kernel n).z)
    (C : ℝ) (hamp : (r.kernel n).W - (r.kernel n).w q ≤ C) :
    outerCharge r n q ≤ 2*C := by
  classical
  let k := r.kernel n
  have hC : 0 ≤ C := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hamp
  have hstep (v : ℕ) : primeBand v k.z k.z = ∅ := by
    ext p; simp [primeBand]
  have hsub : quotientWindow n q ⊆ Ioc (n^2 / q) (n^2 / q + 4) := by
    intro v hv
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hv
    refine mem_Ioc.mpr ⟨hl, hu.trans ?_⟩
    calc
      (n^2 + 2*n)/q ≤ (n^2 + 4*q)/q := Nat.div_le_div_right (by omega)
      _ = _ := Nat.add_mul_div_right _ _ hq
  have htotal := sum_le_sum_of_subset_of_nonneg
    (f := fun v : ℕ => if 2 ∣ v then (0:ℝ) else C) hsub (by
      intro v _ _; split_ifs <;> first | exact hC | exact le_rfl)
  rw [outerCharge_eq_quotient _ _ _ hq]
  unfold quotientMass
  calc
    _ ≤ ∑ v ∈ quotientWindow n q, if 2 ∣ v then 0 else C := by
      apply sum_le_sum
      intro v hv
      have hpos : 0 < v := (Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1
      change windowWeight n r.delta (v*q) * markCharge k q v ≤ _
      change k.cut q = k.z at hcut
      rw [markCharge, hcut, hstep, sum_empty, add_zero]
      by_cases hev : 2 ∣ v
      · have h2 := Nat.prime_two.mem_primeFactors hev hpos.ne'
        have hnrough : ¬ ∀ p ∈ v.primeFactors, k.z ≤ (p : ℝ) := by
          intro hr; exact hz.not_ge (by simpa using hr 2 h2)
        simp only [ite_eq_left hev, siftIndicator, ite_eq_right hnrough, mul_zero, le_refl]
      · simp only [ite_eq_right hev, siftIndicator]
        split_ifs
        · rw [mul_one]
          exact (mul_le_mul_of_nonneg_right
            (weight_le_one n (v*q) r.delta hn (Rat.cast_pos.mpr hd))
            (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W))).trans
            (by rw [one_mul]; exact hamp)
        · simpa using hC
    _ ≤ 2*C := htotal.trans_eq (odd_four (n^2/q) C)

private theorem six_count (s : ℕ) : wheelCount 6 s 6 ≤ 2 := by
  have hper (i : ℕ) : (s+i).Coprime 6 ↔ (s%6+i).Coprime 6 := by
    conv_lhs => rw [show s+i = (s%6+i) + 6*(s/6) by omega]
    exact Nat.coprime_add_mul_left_left _ _ _
  simp only [wheelCount, hper]
  have h : ∀ t : Fin 6, wheelCount 6 t 6 ≤ 2 := by decide
  exact h ⟨s%6, Nat.mod_lt _ (by decide)⟩

/-- Average the at-most-two survivors in each translate of the shortened
window. The inner marked band is empty at this cutoff. -/
theorem short_window_charge_six (r : BandRow) (n q : ℕ) (hn : 0 < n) (hq : 0 < q)
    (hd : 0 < (r.delta:ℝ)) (hlen : (1-(r.delta:ℝ))*(2*n) ≤ 6*(q:ℝ))
    (hz : 3 < (r.kernel n).z) (hcut : (r.kernel n).cut q = (r.kernel n).z)
    (C : ℝ) (hamp : (r.kernel n).W - (r.kernel n).w q ≤ C) :
    outerCharge r n q ≤ 2*C := by
  let k := r.kernel n
  have hcutoff (p : ℕ) (hp : p ∈ Nat.primeFactors 6) : (p:ℝ) < k.z := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    change p ∣ 2*3 at hdvd
    rcases hprime.dvd_mul.mp hdvd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h
      exact lt_trans (by norm_num : ((2:ℕ):ℝ)<3) hz
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h
      simpa only [Nat.cast_ofNat] using hz
  have hmass : quotientMass r n q (fun v => siftIndicator v k.z) ≤ 2 :=
    quotientMass_le_shifted_wheel r n q 6 6 2 k.z hn hq (by decide) hd hlen hcutoff six_count
  have hmark (v : ℕ) : markCharge k q v = (k.W-k.w q)*siftIndicator v k.z := by
    have hband : primeBand v k.z k.z = ∅ := by ext p; simp [primeBand]
    change k.cut q = k.z at hcut
    simp only [markCharge, hcut, hband, sum_empty, add_zero]
  rw [outerCharge_eq_quotient r n q hq]
  change quotientMass r n q (markCharge k q) ≤ _
  calc
    _ = (k.W - k.w q) * quotientMass r n q (fun v => siftIndicator v k.z) := by
      unfold quotientMass
      rw [mul_sum]
      exact sum_congr rfl (fun v _ => by rw [hmark, mul_left_comm])
    _ ≤ (k.W - k.w q) * 2 := mul_le_mul_of_nonneg_left hmass
      (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W))
    _ ≤ _ := by linarith only [hamp]

/-- Finite, rational test for the two-survivor estimate. The expPoint
boxes are the proved F4 Taylor enclosures. hi is the closed L upper end. -/
def shortCheck (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let low := LegendreP2.Interval.expPoint 20 ((1/2 - r.tau*e.hi) * r.lo)
  let high := LegendreP2.Interval.expPoint 20 ((1/2 - r.tau*e.lo) * hi)
  decide (0 < r.lo ∧ 0 < r.tau ∧ 0 < r.delta ∧ r.delta < 1 ∧ 0 ≤ r.a ∧
    0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ e.lo ≤ r.U ∧ 1 ≤ 2*r.a + e.lo ∧
    2 ≤ r.tau*r.a*r.lo ∧ 0 ≤ 1/2 - r.tau*e.hi ∧
    0 ≤ r.curve*9*(r.U-1/3) ∧
    e.lo - r.V ≤ r.curve*9*(r.U-1/3)*e.lo^2 ∧ 0 ≤ e.height ∧
    (1-r.delta)*high.hi ≤ 3 ∧ (r.U-e.lo)*r.tau*hi ≤ (1-r.delta)*e.height*low.lo)

private theorem cut_exp (r : BandRow) (n : ℕ) (t : ℚ) :
    r.cut n t = Real.exp ((r.tau : ℝ)*logX n*(t : ℝ)) := by
  simp [BandRow.cut, BandRow.kernel, ← Real.exp_mul]

private theorem exp_half (n : ℕ) (hn : 0 < n) : Real.exp (logX n / 2) = n := by
  rw [logX, Real.log_pow]; push_cast
  rw [show 2 * Real.log n / 2 = Real.log n by ring, Real.exp_log (by positivity)]

theorem shortCheck_paid (s : BandRow) (hi : ℚ) (e : AbelStep)
    (hhi : s.hi = some hi) (test : shortCheck s hi e = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : s.Contains (logX n)) : singletonPaid s n e := by
  simp only [shortCheck, decide_eq_true_eq] at test
  obtain ⟨hl, ht, hd, hd1, ha, hel, helu, heu, hcut, hz, hv, hcurve, hlin,
    hprice, hwidth, hcost⟩ := test
  have hL := hc.1
  have hH := hc.2 hi (by simp [hhi])
  let L := logX n
  let ell := (s.tau : ℝ)*L
  have hLpos : 0 < L := (Rat.cast_pos.mpr hl).trans_le hL
  have hell : 0 < ell := mul_pos (Rat.cast_pos.mpr ht) hLpos
  have hn' : 0 < n := hn
  have hT : ell ≤ (s.tau : ℝ)*hi := mul_le_mul_of_nonneg_left hH (Rat.cast_nonneg.mpr ht.le)
  have hlow := (LegendreP2.Interval.expPoint_sound 20 ((1/2 - s.tau*e.hi)*s.lo)).1
  have hupper := (LegendreP2.Interval.expPoint_sound 20 ((1/2 - s.tau*e.lo)*hi)).2
  have lowfee := (Rat.cast_le (K := ℝ)).mpr hcost
  have hδ : 0 ≤ 1-(s.delta:ℝ) := sub_nonneg.mpr (by exact_mod_cast hd1.le)
  have hwidth' := (Rat.cast_le (K := ℝ)).mpr hwidth
  push_cast at hlow hupper hwidth' lowfee
  have hupper' := (mul_le_mul_of_nonneg_left hupper hδ).trans hwidth'
  have hb := (Rat.cast_nonneg (K := ℝ)).mpr hv
  push_cast at hb
  have ha' : 0 ≤ 1/2 - (s.tau : ℝ)*e.lo := by
    have := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr helu : (e.lo : ℝ) ≤ e.hi)
      (Rat.cast_nonneg.mpr ht.le : 0 ≤ (s.tau : ℝ))
    linarith
  intro q hq hqlo
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hq)
  have hqhi : (q : ℝ) < s.cut n e.hi := by
    exact (Nat.lt_ceil).mp (Nat.lt_of_mem_primesBelow hq)
  rw [cut_exp] at hqlo hqhi
  change Real.exp (ell*(e.lo : ℝ)) ≤ q at hqlo
  change (q : ℝ) < Real.exp (ell*(e.hi : ℝ)) at hqhi
  have nexp : Real.exp (L/2) = n := exp_half n hn'
  have hident (t : ℚ) :
      Real.exp ((1/2 - (s.tau : ℝ)*t)*L) * Real.exp (ell*(t : ℝ)) = n := by
    rw [← Real.exp_add, ← nexp]; congr 1; dsimp [ell]; ring
  have hsmall : (1-(s.delta:ℝ))*Real.exp ((1/2 - (s.tau : ℝ)*e.lo)*L) ≤ 3 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH ha')) hδ).trans hupper'
  have hlen : (1-(s.delta:ℝ))*(2*n) ≤ 6*(q:ℝ) := by
    have h := mul_le_mul hsmall hqlo (Real.exp_pos _).le (by norm_num)
    rw [mul_assoc, hident] at h
    linarith only [h]
  have hkz : (s.kernel n).z = Real.exp (ell*(s.a : ℝ)) := cut_exp s n s.a
  have hzone : 2 ≤ ell*(s.a : ℝ) := by
    have hh : 2 ≤ (s.tau : ℝ)*s.a*s.lo := by exact_mod_cast hz
    have hh' := mul_le_mul_of_nonneg_left hL
      (mul_nonneg (Rat.cast_nonneg.mpr ht.le) (Rat.cast_nonneg.mpr ha) :
        0 ≤ (s.tau : ℝ)*s.a)
    dsimp [ell,L]; linarith
  have hz' : 3 < (s.kernel n).z := by
    rw [hkz]
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr hzone)
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1-2)]
  have hcut' : (s.kernel n).cut q = (s.kernel n).z := by
    apply max_eq_left
    apply (min_le_right ..).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by rw [hkz]; positivity, (div_le_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr ?_⟩
    rw [hkz, sq, ← Real.exp_add]
    have hh : (1:ℝ) ≤ 2*s.a + e.lo := by exact_mod_cast hcut
    change Real.exp ell ≤ _
    calc
      _ ≤ Real.exp (ell*s.a + ell*s.a + ell*e.lo) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh hell.le])
      _ ≤ _ := by rw [Real.exp_add]; gcongr
  have htq : (e.lo : ℝ) ≤ Real.log q / Real.log (s.kernel n).D := by
    change (e.lo : ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [Real.log_exp, le_div_iff₀ hell, mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hqlo
  have hamp : (s.kernel n).W - (s.kernel n).w q ≤ (s.U : ℝ) - e.lo := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hlin
    have hcoef := (Rat.cast_nonneg (K := ℝ)).mpr hcurve
    push_cast at hh hcoef
    have bound : (e.lo : ℝ) - s.V ≤ (s.kernel n).w q :=
      le_min (sub_le_sub_right (Rat.cast_le.mpr heu) _)
        (le_min (sub_le_sub_right htq _) (hh.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hel) htq 2) hcoef)))
    change (s.U : ℝ) - s.V - _ ≤ _
    linarith only [bound]
  have hfactor : ((s.U : ℝ) - e.lo) * ell ≤
      (1 - (s.delta : ℝ)) * e.height * Real.exp ((1/2 - (s.tau : ℝ)*e.hi)*L) := by
    apply (mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr (Rat.cast_le.mpr heu))).trans
    rw [← mul_assoc]
    exact lowfee.trans (mul_le_mul_of_nonneg_left
      (hlow.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hb)))
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd1.le)) (Rat.cast_nonneg.mpr hprice)))
  apply (short_window_charge_six s n q hn' hp.pos (Rat.cast_pos.mpr hd) hlen hz' hcut' _ hamp).trans
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr
  change _ ≤ ((1 - (s.delta : ℝ)) * (2*n) / ell) * e.height
  rw [div_mul_eq_mul_div, le_div_iff₀ hell]
  have hprod := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg q)
  have hprod' := mul_le_mul_of_nonneg_left hqhi.le
    (Real.exp_pos ((1/2 - (s.tau : ℝ)*e.hi)*L)).le
  rw [hident] at hprod'
  have haff := mul_le_mul_of_nonneg_left hprod'
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd1.le)) (Rat.cast_nonneg.mpr hprice) :
      0 ≤ (1 - (s.delta : ℝ))*(e.height : ℝ))
  linarith only [hprod, haff]

end
end LegendreP2.Proofs.G25
