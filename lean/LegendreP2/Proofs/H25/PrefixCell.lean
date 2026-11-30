import LegendreP2.Proofs.H25.Prefix
import LegendreP2.Proofs.H25.Geometry
import LegendreP2.Proofs.G25.WheelRange
import LegendreP2.Proofs.G25.DataAllChecks

/-! S9 §5. Use a short prefix of small primes to upper-bound the actual
charge on either frozen branch. The proof preserves the original q, its
quotient, and its window weight even if q divides the quotient. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25 LegendreP2.Proofs.G23
open LegendreP2.Interval Prefix Finset

private theorem prefixCharge (r : BandRow) (n q : ℕ) (t : DensityTable) (K : ℝ)
    (hq : 0 < q) (hk : (r.kernel n).Valid)
    (hzq : (r.kernel n).z ≤ q) (hy : (q:ℝ) < (r.kernel n).y)
    (hK : (r.kernel n).W - (r.kernel n).w q ≤ K) (hlt : (t.limit:ℝ) < (r.kernel n).z) :
    outerCharge r n q ≤ K * divSiftMass n r.delta t.primes q := by
  classical
  let k := r.kernel n
  have hK0 : 0 ≤ K := (sub_nonneg.mpr (min_le_left _ _ : k.w q ≤ k.W)).trans hK
  unfold outerCharge divSiftMass weightedTotal
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
  change (if q ∣ m then markCharge k q (m/q) else 0) ≤ K * (if divSiftOK t.primes q m then 1 else 0)
  by_cases hd : q ∣ m
  · rw [ite_eq_left hd]
    have hp0 : 0 < m/q := Nat.div_pos
      (Nat.le_of_dvd ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1) hd) hq
    have hh := markCharge_le_rough k (m/q) q hzq K hK
      (fun p hp => (wheel_pair_amplitude k hk hq hy hp).trans hK)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hK0
    by_cases hr : ∀ p ∈ (m/q).primeFactors, k.z ≤ (p:ℝ)
    · have hs : divSiftOK t.primes q m := by
        refine ⟨hd, ?_⟩
        intro p hp hdiv
        obtain ⟨prime,lim⟩ := t.factors p hp
        exact ((Nat.cast_le.mpr lim : (p:ℝ) ≤ t.limit).trans_lt hlt).not_ge
          (hr p (prime.mem_primeFactors hdiv hp0.ne'))
      simp only [siftIndicator, ite_eq_left hr, ite_eq_left hs, le_refl]
    · simp only [siftIndicator, ite_eq_right hr]
      split <;> norm_num
  · have hno : ¬ divSiftOK t.primes q m := fun v => hd v.1
    simp [hd,hno]

def prefixCellCheck (t : DensityTable) (k : ℕ) (r : BandRow) (hi : ℚ) (e : AbelStep) : Bool :=
  let amp := r.U-r.V-min (r.U-r.V) (min (e.lo-r.V) (r.curve*9*(r.U-1/3)*e.lo^2))
  decide (0 < r.lo ∧ 0 < r.tau ∧ 1/5 ≤ r.delta ∧ r.delta ≤ 1/2 ∧ 0 ≤ r.a ∧
    0 ≤ e.lo ∧ e.lo ≤ e.hi ∧ 0 ≤ 1/2-r.tau*e.hi ∧ 0 ≤ r.curve*9*(r.U-1/3) ∧
    (t.limit:ℚ) < (expPoint 16 (r.tau*r.a*r.lo)).lo ∧ k < 512 ∧
    (17/16:ℚ)^k ≤ 32*(profileWidths r hi e).lo ∧
    (amp*((t.entries k).hi:ℚ)/sieveScale)*(r.tau*hi) ≤ e.height)

theorem prefixCell_paid (t : DensityTable) (k : ℕ) {r : BandRow} {hi : ℚ} {e : AbelStep}
    (hh : r.hi = some hi) (ok : prefixCellCheck t k r hi e = true) (n : ℕ)
    (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hk : (r.kernel n).Valid)
    (domain : ∀ q, G25.InCell r n e q → (r.kernel n).z ≤ q ∧ (q:ℝ) < (r.kernel n).y) :
    singletonPaid r n e := by
  simp only [prefixCellCheck,decide_eq_true_eq] at ok
  obtain ⟨hl,ht,hd,hd1,ha,he0,he,hx,hm,htop,hkcap,hsize,hpay⟩ := ok
  let ell := (r.tau:ℝ)*logX n
  let a : ℝ := r.U-r.V-min ((r.U:ℝ)-r.V) (min ((e.lo:ℝ)-r.V)
    ((r.curve:ℝ)*9*(r.U-1/3)*e.lo^2))
  have hql := Rat.cast_pos (K := ℝ) |>.mpr ht
  have hell : 0 < ell := mul_pos hql ((Rat.cast_pos.mpr hl).trans_le hc.1)
  have hEll : ell ≤ (r.tau:ℝ)*hi := mul_le_mul_of_nonneg_left
    (hc.2 hi (by simp [hh])) hql.le
  have hδ : (1:ℝ)/5 ≤ r.delta ∧ (r.delta:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      And.intro ((Rat.cast_le (K := ℝ)).mpr hd) ((Rat.cast_le (K := ℝ)).mpr hd1)
  have hcZ : (t.limit:ℝ) < (r.kernel n).z := by
    have htop' := (Rat.cast_lt (K := ℝ)).mpr htop
    have hExp := htop'.trans_le (expPoint_sound 16 _).1
    push_cast at hExp
    change (t.limit:ℝ) < r.cut n r.a
    rw [cut_exponential,mul_right_comm]
    exact hExp.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.1
      (mul_nonneg hql.le (Rat.cast_nonneg.mpr ha))))
  intro q hp hlow
  have mem : G25.InCell r n e q := ⟨hp,hlow⟩
  obtain ⟨hz,hy⟩ := domain q mem
  have prime := Nat.prime_of_mem_primesBelow (show q ∈ Nat.primesBelow _ from hp)
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr prime.pos
  have tlo : (e.lo:ℝ) ≤ Real.log q / Real.log (r.kernel n).D := by
    change (e.lo:ℝ) ≤ Real.log q / Real.log (Real.exp ell)
    rw [cut_exponential] at hlow
    rw [Real.log_exp,le_div_iff₀ hell,mul_comm]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlow
  have hcoef := (Rat.cast_nonneg (K := ℝ)).mpr hm
  push_cast at hcoef
  have hA : (r.kernel n).W - (r.kernel n).w q ≤ a := by
    apply sub_le_sub_left
    apply min_le_min le_rfl (min_le_min (sub_le_sub_right tlo _) _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr he0) tlo 2) hcoef
  have ha0 : 0 ≤ a := (sub_nonneg.mpr (min_le_left _ _)).trans hA
  let x := (1-(r.delta:ℝ))*(2*n)/q
  have x0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith only [hδ.2]) (by positivity)) hq.le
  have width := (profileWidth_bounds r hi e n q hn hc hh ht (by linarith) he hx mem).1
  have size' := (Rat.cast_le (K := ℝ)).mpr hsize
  push_cast at size'
  have low : (17/16:ℝ)^k ≤ 32*x := size'.trans (mul_le_mul_of_nonneg_left width (by norm_num))
  have cap : (17/16:ℝ)^k*(q:ℝ) ≤ ((1-(r.delta:ℝ))*(2*n))*32 := by
    apply (le_div_iff₀ hq).mp
    exact low.trans_eq (by dsimp [x]; ring)
  have pay := (Rat.cast_le (K := ℝ)).mpr hpay
  push_cast at pay
  let rate : ℝ := ((t.entries k).hi:ℝ)/sieveScale
  change a * ((t.entries k).hi:ℝ) / sieveScale * ((r.tau:ℝ)*hi) ≤ (e.height:ℝ) at pay
  have paid : a*rate ≤ (e.height:ℝ)/ell := by
    apply (le_div_iff₀ hell).mpr
    exact (mul_le_mul_of_nonneg_left hEll (mul_nonneg ha0 (by dsimp [rate]; positivity))).trans
      (by simpa only [rate,mul_div_assoc] using pay)
  calc
    _ ≤ a * divSiftMass n r.delta t.primes q := prefixCharge r n q t a prime.pos hk hz hy hA hcZ
    _ ≤ a * (x*((t.entries k).hi:ℝ)/sieveScale) :=
      mul_le_mul_of_nonneg_left (prefixMassUpper t n q k r.delta hn prime.pos hδ hkcap cap) ha0
    _ = x*(a*rate) := by dsimp [rate]; ring
    _ ≤ x*((e.height:ℝ)/ell) := mul_le_mul_of_nonneg_left paid x0
    _ = _ := by dsimp [x,ell,BandRow.unitMass]; ring

end LegendreP2.Proofs.H25
