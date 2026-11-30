import LegendreP2.Proofs.G25.WheelRange
import LegendreP2.Proofs.G24.Wheel2310
import LegendreP2.Proofs.G24.WheelCap

/-! S9 §5, S8 FINITE8. Lift a certified table of translated counts to the
original trapezoid. The slicing argument generalizes G25.WheelRange to
any certified period, and uses the G24 proof for modulus 2310. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Interval

structure CertifiedWheel where
  period : ℕ
  cap : ℕ → ℕ
  threshold : ℚ
  positive : 0 < period
  sound : ∀ s b, b < period → wheelCount period s b ≤ cap b
  cutoff : ∀ (r : BandRow) (n : ℕ), r.Contains (logX n) → 0 < r.tau → 0 ≤ r.a →
    threshold ≤ r.tau*r.a*r.lo → ∀ p ∈ period.primeFactors, (p:ℝ) < (r.kernel n).z

def wheel2310 : CertifiedWheel where
  period := 2310
  cap := G24.wheel2310Cap
  threshold := 3
  positive := by decide
  sound s b hb := by
    apply le_trans _ (G24.wheel2310Cap_sound b hb)
    simpa only [wheelCount, Nat.add_comm s] using G24.wheelCap_sound 2310 b s (by decide)
  cutoff r n hc ht ha hz := by
    have hp : ∀ p ∈ Nat.primeFactors 2310, p ≤ 11 := by decide +kernel
    have he : (11:ℚ) < (expPoint 10 3).lo := by decide +kernel
    have hr : (11:ℝ) < Real.exp 3 := (Rat.cast_lt.mpr he).trans_le (by
      simpa using (expPoint_sound 10 3).1)
    have hh : (3:ℝ) ≤ (r.tau:ℝ)*r.a*r.lo := by exact_mod_cast hz
    intro p hm
    change (p:ℝ) < r.cut n r.a
    rw [cut_exponential, mul_right_comm]
    exact (show (p:ℝ) ≤ 11 by exact_mod_cast hp p hm).trans_lt (hr.trans_le
      (Real.exp_le_exp.mpr (hh.trans (mul_le_mul_of_nonneg_left hc.1
        (mul_nonneg (Rat.cast_nonneg.mpr ht.le) (Rat.cast_nonneg.mpr ha))))))

def wideTest (m : CertifiedWheel) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let w := profileWidths r hi e
  let b₀ := ⌈w.lo⌉₊
  let b₁ := ⌈w.hi⌉₊
  decide (0 < r.tau ∧ 0 < r.lo ∧ 0 < r.delta ∧ r.delta < 1 ∧
    0 ≤ r.a ∧ m.threshold ≤ r.tau*r.a*r.lo ∧ 0 ≤ e.lo ∧ e.lo ≤ e.hi ∧
    0 ≤ 1/2-r.tau*e.hi ∧ e.lo ≤ r.U ∧ 0 ≤ r.curve*9*(r.U-1/3) ∧
    e.lo-r.V ≤ r.curve*9*(r.U-1/3)*e.lo^2 ∧ 0 ≤ e.height ∧ b₁ < m.period) &&
    (List.range' b₀ (b₁+1-b₀)).all (fun b =>
      decide ((r.U-e.lo)*r.tau*hi*(m.cap b) ≤ e.height * max w.lo ((b:ℚ)-1)))

theorem wideTest_wheel (m : CertifiedWheel) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hhi : r.hi = some hi) (test : wideTest m r hi e = true) : WheelCountJob r e := by
  simp only [wideTest, Bool.and_eq_true,decide_eq_true_eq] at test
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
  change (r.U-e.lo)*r.tau*hi*(m.cap b:ℚ) ≤ e.height * max w.lo ((b:ℚ)-1) at pay
  have hr := (Rat.cast_le (K := ℝ)).mpr pay
  push_cast at hr
  have hmax : max (w.lo:ℝ) ((b:ℝ)-1) ≤ x :=
    max_le hxl (by have h := Nat.ceil_lt_add_one hx; change (b:ℝ) < x+1 at h; linarith)
  have bsize : b < m.period := bHi.trans_lt hsize
  have hw' : (1-(r.delta:ℝ))*(2*n) ≤ (b:ℝ)*q :=
    (div_le_iff₀ hq).mp (Nat.le_ceil x)
  have hmass := quotientMass_le_shifted_wheel r n q m.period b (m.cap b) k.z hn hp.pos
    m.positive (Rat.cast_pos.mpr hd) hw' (m.cutoff r n hc ht ha hz)
    (fun s => m.sound s b bsize)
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
  have normpay : ((r.U:ℝ)-e.lo) * m.cap b ≤ x*e.height/ell := by
    apply (le_div_iff₀ hell).mpr
    calc
      _ ≤ ((r.U:ℝ)-e.lo) * m.cap b * ((r.tau:ℝ)*hi) :=
        mul_le_mul_of_nonneg_left hell' (mul_nonneg (hA.trans hamp) (Nat.cast_nonneg _))
      _ = ((r.U:ℝ)-e.lo)*r.tau*hi*(m.cap b:ℝ) := by ring
      _ ≤ _ := hr.trans ((mul_le_mul_of_nonneg_left hmax (Rat.cast_nonneg.mpr hfee)).trans_eq (mul_comm ..))
  calc
    _ ≤ (k.W-k.w q) * (m.cap b:ℝ) := mul_le_mul_of_nonneg_left hmass hA
    _ ≤ _ := (mul_le_mul_of_nonneg_right hamp (Nat.cast_nonneg _)).trans normpay
    _ = _ := by dsimp only [BandRow.unitMass,x,ell]; ring

def largeAt (i : Fin 38) (j : ℕ) : Bool :=
  let r := (frozenRow i).band
  match (packedRow i).codes[j]?, r.hi with
  | some c, some h => decide (1 ≤ 2*r.a+(rowStep i c).lo) && wideTest wheel2310 r h (rowStep i c)
  | _, _ => false

theorem largeAt_sound (i : Fin 38) (j : ℕ) (ok : largeAt i j = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧ ∀ n : ℕ, 1 ≤ n →
      (frozenRow i).band.Contains (logX n) → singletonPaid (frozenRow i).band n (rowStep i c) := by
  unfold largeAt at ok
  cases eqn : (packedRow i).codes[j]? with
  | none => simp [eqn] at ok
  | some c =>
    cases hb : (frozenRow i).band.hi with
    | none => simp [eqn,hb] at ok
    | some b =>
      simp only [eqn,hb,Bool.and_eq_true,decide_eq_true_eq] at ok
      have job := wideTest_wheel wheel2310 hb ok.2
      have ck := ok.2
      simp only [wideTest,Bool.and_eq_true,decide_eq_true_eq] at ck
      exact ⟨c,rfl,highWheel_paid ck.1.1 ck.1.2.1 job ok.1⟩

end LegendreP2.Proofs.H25
