import LegendreP2.Proofs.G25.Negative
import LegendreP2.Proofs.G25.WheelProfile

/-! S9 §5 / S8 FINITE8. Choose the wheel width from the actual n and q.
A rational interval bounds x=(1−δ)2n/q, and on each slice ceil(x)=b
the available mass is at least max(x_lo,b−1). The same width pays the
translated quotient window for every phase. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton LegendreP2.Interval
noncomputable section

def profileWidths (r : BandRow) (hi : ℚ) (e : AbelStep) : Box :=
  let lo := (expPoint 16 ((1/2-r.tau*e.hi)*r.lo)).lo
  let up := (expPoint 16 ((1/2-r.tau*e.lo)*hi)).hi
  ⟨2*(1-r.delta)*lo, 2*(1-r.delta)*up⟩

def profileTest (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w := profileWidths r hi e
  let b₀ := ⌈w.lo⌉₊
  let b₁ := ⌈w.hi⌉₊
  decide (0 < r.tau ∧ 0 < r.lo ∧ 0 < r.delta ∧ r.delta < 1 ∧
    0 ≤ r.a ∧ 3 ≤ r.tau*r.a*r.lo ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧
    0 ≤ 1/2-r.tau*e.hi ∧ e.lo ≤ r.U ∧ 0 ≤ r.curve*9*(r.U-1/3) ∧
    e.lo-r.V ≤ r.curve*9*(r.U-1/3)*e.lo^2 ∧ 0 ≤ e.height ∧ b₁ ≤ 128) &&
    (List.range' b₀ (b₁+1-b₀)).all (fun b =>
      decide ((r.U-e.lo)*r.tau*hi*(profileCap b) ≤
        e.height * max w.lo ((b:ℚ)-1)))

theorem profileWidth_bounds (r : BandRow) (hi : ℚ) (e : AbelStep) (n q : ℕ)
    (hn : 1 ≤ n) (hL : r.Contains (logX n)) (hhi : r.hi = some hi)
    (ht : 0 < r.tau) (hd : r.delta < 1) (he : e.lo ≤ e.hi)
    (hpos : 0 ≤ 1/2-r.tau*e.hi) (hcell : InCell r n e q) :
    let x := (1-(r.delta:ℝ))*(2*n)/q
    ((profileWidths r hi e).lo : ℝ) ≤ x ∧ x ≤ ((profileWidths r hi e).hi : ℝ) := by
  obtain ⟨hp,hqlo⟩ := hcell
  have hqhi : (q:ℝ) < r.cut n e.hi :=
    Nat.lt_ceil.mp (Nat.lt_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp))
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesBelow hp).pos
  rw [cut_exponential] at hqhi hqlo
  let L := logX n
  let E (t : ℚ) := Real.exp ((1/2-(r.tau:ℝ)*t)*L)
  have same (t : ℚ) : E t * Real.exp ((r.tau:ℝ)*L*t) = n := by
    dsimp [E]
    rw [← Real.exp_add, show (1/2-(r.tau:ℝ)*t)*L+(r.tau:ℝ)*L*t = L/2 by ring]
    dsimp [L,logX]
    rw [Real.log_pow]; push_cast
    rw [show 2*Real.log n / 2 = Real.log n by ring, Real.exp_log (by positivity)]
  have lo : E e.hi ≤ (n:ℝ)/q := (le_div_iff₀ hq).mpr
    ((mul_le_mul_of_nonneg_left hqhi.le (Real.exp_pos _).le).trans_eq (same e.hi))
  have up : (n:ℝ)/q ≤ E e.lo := (div_le_iff₀ hq).mpr
    ((same e.lo).symm.trans_le (mul_le_mul_of_nonneg_left hqlo (Real.exp_pos _).le))
  have hlo := (expPoint_sound 16 ((1/2-r.tau*e.hi)*r.lo)).1
  have hup := (expPoint_sound 16 ((1/2-r.tau*e.lo)*hi)).2
  have hcoef := (Rat.cast_nonneg (K := ℝ)).mpr hpos
  push_cast at hlo hup hcoef
  have hsmall := (hlo.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hL.1 hcoef))).trans lo
  have hcoef' : 0 ≤ 1/2-(r.tau:ℝ)*e.lo :=
    hcoef.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr he) (Rat.cast_nonneg.mpr ht.le)) _)
  have hbig := up.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hL.2 hi (by simp [hhi])) hcoef')).trans hup)
  have hd' : 0 ≤ 2*(1-(r.delta:ℝ)) := by
    have : (r.delta:ℝ) ≤ 1 := by exact_mod_cast hd.le
    linarith
  have l := mul_le_mul_of_nonneg_left hsmall hd'
  have u := mul_le_mul_of_nonneg_left hbig hd'
  dsimp only [profileWidths]
  push_cast
  rw [show (1-(r.delta:ℝ))*(2*n)/q = 2*(1-(r.delta:ℝ))*((n:ℝ)/q) by ring]
  exact ⟨l,u⟩

theorem profileCutoff (r : BandRow) (n : ℕ) (hL : r.Contains (logX n))
    (ht : 0 < r.tau) (ha : 0 ≤ r.a) (hz : 3 ≤ r.tau*r.a*r.lo) :
    ∀ p ∈ Nat.primeFactors 210, (p:ℝ) < (r.kernel n).z := by
  have hp : ∀ p ∈ Nat.primeFactors 210, p ≤ 7 := by
    intro p hm
    obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp hm
    change p ∣ 2*(3*(5*7)) at divides
    rcases prime.dvd_mul.mp divides with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h).trans (by decide)
    rcases prime.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 3) h).trans (by decide)
    rcases prime.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide : 0 < 5) h).trans (by decide)
    · exact Nat.le_of_dvd (by decide) h
  have hthree : (7:ℚ) < (expPoint 10 3).lo := by decide +kernel
  have hexp : (7:ℝ) < Real.exp 3 := (Rat.cast_lt.mpr hthree).trans_le (by
    simpa using (expPoint_sound 10 3).1)
  have hprod : (3:ℝ) ≤ (r.tau:ℝ)*r.a*r.lo := by exact_mod_cast hz
  intro p hm
  change (p:ℝ) < r.cut n r.a
  rw [cut_exponential, mul_right_comm]
  exact (Nat.cast_le.mpr (hp p hm) : (p : ℝ) ≤ (7:ℕ)).trans_lt
    (hexp.trans_le (Real.exp_le_exp.mpr (hprod.trans
      (mul_le_mul_of_nonneg_left hL.1 (mul_nonneg (Rat.cast_nonneg.mpr ht.le) (Rat.cast_nonneg.mpr ha))))))

/-- A successful finite test produces the full translated wheel job. -/
theorem profileTest_wheel {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hhi : r.hi = some hi) (test : profileTest r hi e = true) : WheelCountJob r e := by
  simp only [profileTest, Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨ht,hl,hd,hd1,ha,hz,helo,he,hcoef,heu,hcur,ham,hfee,hsize⟩, hlist⟩ := test
  intro n hn hc q hcell
  let w := profileWidths r hi e
  let x := (1-(r.delta:ℝ))*(2*n)/q
  let b := ⌈x⌉₊
  let ell := (r.tau:ℝ)*logX n
  let k := r.kernel n
  have hp := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hcell.1)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr hp.pos
  have hd' : (r.delta:ℝ) < 1 := by exact_mod_cast hd1
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) (by positivity)) hq.le
  have hell : 0 < ell := mul_pos (Rat.cast_pos.mpr ht) ((Rat.cast_pos.mpr hl).trans_le hc.1)
  have ⟨hxl,hxu⟩ := profileWidth_bounds r hi e n q hn hc hhi ht hd1 he hcoef hcell
  have bLo : ⌈w.lo⌉₊ ≤ b := by
    apply Nat.ceil_le.mpr
    have h : (w.lo:ℝ) ≤ (b:ℝ) := hxl.trans (Nat.le_ceil x)
    exact_mod_cast h
  have bHi : b ≤ ⌈w.hi⌉₊ := by
    apply Nat.ceil_le.mpr
    exact hxu.trans (by exact_mod_cast Nat.le_ceil w.hi)
  have hbmem : b ∈ List.range' ⌈w.lo⌉₊ (⌈w.hi⌉₊+1-⌈w.lo⌉₊) := by
    rw [List.mem_range'_1]
    omega
  have pay := of_decide_eq_true (List.all_eq_true.mp hlist b hbmem)
  change (r.U-e.lo)*r.tau*hi*(profileCap b:ℚ) ≤ e.height * max w.lo ((b:ℚ)-1) at pay
  have hr := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at hr
  have hmax : max (w.lo:ℝ) ((b:ℝ)-1) ≤ x :=
    max_le hxl (by have h := Nat.ceil_lt_add_one hx; change (b:ℝ) < x+1 at h; linarith)
  have bsize : b ≤ 128 := bHi.trans hsize
  have hw' : (1-(r.delta:ℝ))*(2*n) ≤ (b:ℝ)*q :=
    (div_le_iff₀ hq).mp (Nat.le_ceil x)
  have hmass := quotientMass_le_shifted_wheel r n q 210 b (profileCap b) k.z hn hp.pos
    (by decide) (Rat.cast_pos.mpr hd) hw' (profileCutoff r n hc ht ha hz)
    (fun s => profileCap_sound s b bsize)
  have hqlo := hcell.2
  rw [cut_exponential] at hqlo
  have tq : (e.lo : ℝ) ≤ Real.log q / Real.log k.D := by
    change (e.lo : ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [Real.log_exp, le_div_iff₀ hell, mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hqlo
  have ham' := (Rat.cast_le (K := ℝ)).mpr ham
  have hcur' := (Rat.cast_nonneg (K := ℝ)).mpr hcur
  push_cast at ham' hcur'
  have bound : (e.lo:ℝ)-r.V ≤ k.w q :=
    le_min (sub_le_sub_right (Rat.cast_le.mpr heu) _) (le_min (sub_le_sub_right tq _)
      (ham'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Rat.cast_nonneg.mpr helo) tq 2) hcur')))
  have hamp : k.W - k.w q ≤ (r.U:ℝ) - e.lo := by
    change (r.U:ℝ) - r.V - _ ≤ _
    linarith only [bound]
  have hA : 0 ≤ k.W-k.w q := sub_nonneg.mpr (min_le_left _ _)
  have hell' : ell ≤ (r.tau:ℝ)*hi := mul_le_mul_of_nonneg_left
    (hc.2 hi (by simp [hhi])) (Rat.cast_nonneg.mpr ht.le)
  have normpay : ((r.U:ℝ)-e.lo) * profileCap b ≤ x*e.height/ell := by
    apply (le_div_iff₀ hell).mpr
    calc
      _ ≤ ((r.U:ℝ)-e.lo) * profileCap b * ((r.tau:ℝ)*hi) :=
        mul_le_mul_of_nonneg_left hell' (mul_nonneg (hA.trans hamp) (Nat.cast_nonneg _))
      _ = ((r.U:ℝ)-e.lo)*r.tau*hi*(profileCap b:ℝ) := by ring
      _ ≤ _ := hr.trans ((mul_le_mul_of_nonneg_left hmax (Rat.cast_nonneg.mpr hfee)).trans_eq (mul_comm ..))
  calc
    _ ≤ (k.W-k.w q) * (profileCap b:ℝ) := mul_le_mul_of_nonneg_left hmass hA
    _ ≤ _ := (mul_le_mul_of_nonneg_right hamp (Nat.cast_nonneg _)).trans normpay
    _ = _ := by dsimp only [BandRow.unitMass,x,ell]; ring

/-- Above 1−2a the inner marked band is empty, so the wheel job alone
pays the actual charge. This specialization needs no geometric API. -/
theorem highWheel_paid {r : BandRow} {e : AbelStep}
    (ht : 0 < r.tau) (hl : 0 < r.lo) (job : WheelCountJob r e) (large : 1 ≤ 2*r.a+e.lo)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) : singletonPaid r n e := by
  let k := r.kernel n
  let ell := (r.tau:ℝ)*logX n
  have hell : 0 < ell := mul_pos (Rat.cast_pos.mpr ht)
    ((Rat.cast_pos.mpr hl).trans_le hc.1)
  intro q hp hqlo
  have hjob := job n hn hc q ⟨hp,hqlo⟩
  have hq := (Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)).pos
  rw [cut_exponential] at hqlo
  have hz : k.z = Real.exp (ell*(r.a:ℝ)) := cut_exponential r n r.a
  have hcut : k.cut q = k.z := by
    apply max_eq_left
    apply (min_le_right ..).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by rw [hz]; positivity, (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr ?_⟩
    rw [hz,sq,← Real.exp_add]
    have hh : (1:ℝ) ≤ 2*r.a + e.lo := by exact_mod_cast large
    change Real.exp ell ≤ _
    calc
      _ ≤ Real.exp (ell*r.a+ell*r.a+ell*e.lo) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hh hell.le])
      _ ≤ _ := by rw [Real.exp_add]; gcongr
  have hmark (v : ℕ) : markCharge k q v = (k.W-k.w q)*siftIndicator v k.z := by
    have emp : primeBand v k.z k.z = ∅ := by ext p; simp [primeBand]
    simp only [markCharge,hcut,emp,Finset.sum_empty,add_zero]
  rw [outerCharge_eq_quotient _ _ _ hq]
  change quotientMass r n q (markCharge k q) ≤ _
  calc
    _ = (k.W-k.w q)*quotientMass r n q (fun v => siftIndicator v k.z) := by
      unfold quotientMass
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by rw [hmark,mul_left_comm])
    _ ≤ _ := hjob

theorem profileTest_paid {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hhi : r.hi = some hi) (test : profileTest r hi e = true) (large : 1 ≤ 2*r.a+e.lo)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) : singletonPaid r n e := by
  have job := profileTest_wheel hhi test
  simp only [profileTest,Bool.and_eq_true,decide_eq_true_eq] at test
  exact highWheel_paid test.1.1 test.1.2.1 job large n hn hc

end
end LegendreP2.Proofs.G25
