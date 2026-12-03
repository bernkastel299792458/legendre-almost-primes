import LegendreP2.Proofs.H28.FreqKernel
import LegendreP2.Proofs.G17.B1
import Mathlib.Analysis.Real.Pi.Bounds

/-! S7 FOURIER_PROOF, shared F-SQ and F-ROS moments. A list of disjoint
integer frequency intervals prices the flat, inverse-square-root and
fourth-root sums. Its cost depends on the list length, not the order K. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

inductive FrequencyPower | flat | invRoot | fourthRoot
  deriving DecidableEq

def FrequencyPower.factor (p : FrequencyPower) (k : ℕ) : ℝ :=
  match p with
  | .flat => 1
  | .invRoot => 1 / Real.sqrt k
  | .fourthRoot => Real.sqrt (Real.sqrt k)

def gridTerm (p : FrequencyPower) (K k : ℕ) : ℝ :=
  let J : ℝ := K+1
  p.factor k * (vaalerW (k/J)/(Real.pi*k)+(1-k/J)/J)

/-- The exact single-frequency branch, including S5's zero cutoff exponent. -/
theorem moments_one (p : FrequencyPower) :
    ∑ k ∈ Icc 1 1, gridTerm p 1 k = 1/(2*Real.pi)+1/4 := by
  have cot : Real.cot (Real.pi*(1/2)) = 0 := by
    rw [show Real.pi*(1/2) = Real.pi/2 by ring,
      Real.cot_eq_cos_div_sin,Real.cos_pi_div_two,zero_div]
  cases p <;> norm_num [gridTerm,FrequencyPower.factor,vaalerW,cot] <;>
    ring

structure FrequencyBin where
  stop : ℕ
  lowerRoot : ℕ
  upperRoot : ℕ
  flatFee : ℕ
  inverseFee : ℕ
  fourthFee : ℕ
  deriving DecidableEq

def FrequencyBin.fee (b : FrequencyBin) : FrequencyPower → ℕ
  | .flat => b.flatFee
  | .invRoot => b.inverseFee
  | .fourthRoot => b.fourthFee

def feeScale : ℕ := 10^9

def FrequencyBin.valid (b : FrequencyBin) (K start : ℕ) : Bool :=
  let J : ℚ := K+1
  let a := start/J
  let z := (b.stop-1:ℕ)/J
  let flat := kernelCap a z 4 / ((3141592/1000000)*start) + (1-a)/J
  let root0 := (b.lowerRoot:ℚ)/feeScale
  let root1 := (b.upperRoot:ℚ)/feeScale
  let count : ℚ := (b.stop:ℚ)-(start:ℚ)
  decide (1 ≤ start ∧ start < b.stop ∧ b.stop ≤ K+1 ∧
    0 < root0 ∧ root0^2 ≤ start ∧ 0 ≤ root1 ∧ (b.stop-1:ℕ) ≤ root1^4 ∧
    0 ≤ kernelCap a z 4 ∧
    count*flat ≤ (b.flatFee:ℚ)/feeScale ∧
    count*flat/root0 ≤ (b.inverseFee:ℚ)/feeScale ∧
    count*flat*root1 ≤ (b.fourthFee:ℚ)/feeScale)

def checkBins (K start : ℕ) : List FrequencyBin → Bool
  | [] => decide (start = K+1)
  | b :: bs => b.valid K start && checkBins K b.stop bs

private theorem band_sound (K lo : ℕ) (b : FrequencyBin) (p : FrequencyPower)
    (valid : b.valid K lo = true) :
    (∑ k ∈ Ico lo b.stop, gridTerm p K k) ≤ (b.fee p:ℝ)/feeScale := by
  obtain ⟨hl, hls, hk, root0, sq0, root1, sq1, capPos, f0, f1, f2⟩ := of_decide_eq_true valid
  let J : ℝ := K+1
  let a : ℚ := (lo:ℚ)/(K+1)
  let z : ℚ := ((b.stop-1:ℕ):ℚ)/(K+1)
  let cap : ℝ := kernelCap a z 4
  let price : ℝ := cap / ((3141592/1000000)*lo) + (1-(a:ℝ))/J
  let u : ℝ := (b.lowerRoot:ℝ)/feeScale
  let v : ℝ := (b.upperRoot:ℝ)/feeScale
  let factor : ℝ := match p with | .flat => 1 | .invRoot => 1/u | .fourthRoot => v
  have jp : 0 < J := by dsimp [J]; positivity
  have lp : 0 < (lo:ℝ) := by exact_mod_cast hl
  have hlK : b.stop - 1 ≤ K := by omega
  have z1 : z ≤ 1 := by
    dsimp [z]
    rw [div_le_one (by positivity)]
    exact_mod_cast (show b.stop-1 ≤ K+1 by omega)
  have leu : 0 < u := by
    simpa only [u,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_pos (K:=ℝ)).mpr root0
  have lev : 0 ≤ v := by
    simpa only [v,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_nonneg (K:=ℝ)).mpr root1
  have su : u^2 ≤ lo := by
    simpa only [u,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr sq0
  have sv : ((b.stop-1:ℕ):ℝ) ≤ v^4 := by
    simpa only [v,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr sq1
  have cpp : 0 ≤ cap := (Rat.cast_nonneg (K:=ℝ)).mpr capPos
  have bound (k : ℕ) (mem : k ∈ Ico lo b.stop) : gridTerm p K k ≤ factor*price := by
    obtain ⟨lk,ks⟩ := mem_Ico.mp mem
    have ks' : k ≤ b.stop-1 := by omega
    have lkR : (lo:ℝ) ≤ k := by exact_mod_cast lk
    have ksR : (k:ℝ) ≤ ((b.stop-1:ℕ):ℝ) := by exact_mod_cast ks'
    have kp := lp.trans_le lkR
    have hz := div_pos kp jp
    have hz1 : (k:ℝ)/J < 1 := (div_lt_one jp).mpr (by dsimp [J]; exact_mod_cast (show k < K+1 by omega))
    have al : (a:ℝ) ≤ (k:ℝ)/J := by
      dsimp [a,J]; push_cast; gcongr
    have zh : (k:ℝ)/J ≤ (z:ℝ) := by
      dsimp [z,J]; push_cast only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]; gcongr
    have c := vaalerW_le_kernelCap 4 (show 0 ≤ a by dsimp [a]; positivity) al zh z1 hz hz1
    have pi : (3141592/1000000:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d6]
    have termPrice : vaalerW (k/J)/(Real.pi*k)+(1-k/J)/J ≤ price := by
      apply add_le_add
      · calc
          _ ≤ cap/(Real.pi*k) := div_le_div_of_nonneg_right c (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left cpp (by positivity) (mul_le_mul pi lkR lp.le Real.pi_pos.le)
      · exact div_le_div_of_nonneg_right (sub_le_sub_left al _) jp.le
    have hnonneg : 0 ≤ vaalerW (k/J)/(Real.pi*k)+(1-k/J)/J := by
      have w := (LegendreP2.Proofs.G17.vaalerBound.1 _ ⟨hz,hz1⟩).1
      exact add_nonneg (div_nonneg w (by positivity)) (div_nonneg (by linarith) jp.le)
    have pf : p.factor k ≤ factor := by
      cases p with
      | flat => rfl
      | invRoot =>
        apply one_div_le_one_div_of_le leu
        exact Real.le_sqrt_of_sq_le (su.trans lkR)
      | fourthRoot =>
        apply (Real.sqrt_le_iff).mpr ⟨lev, ?_⟩
        apply (Real.sqrt_le_iff).mpr ⟨sq_nonneg _, ?_⟩
        nlinarith only [ksR,sv]
    have fp : 0 ≤ factor := by cases p <;> simp [factor] <;> positivity
    exact mul_le_mul pf termPrice hnonneg fp
  have numR : ((b.stop-lo:ℕ):ℝ) = (b.stop:ℝ)-lo := Nat.cast_sub hls.le
  apply (sum_le_sum bound).trans
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, numR]
  cases p with
  | flat =>
    have fee := (Rat.cast_le (K:=ℝ)).mpr f0
    push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at fee
    change _ ≤ (b.flatFee:ℝ)/feeScale
    convert fee using 1 <;> dsimp [factor,price,cap,a,z,J] <;> push_cast <;> ring
  | invRoot =>
    have fee := (Rat.cast_le (K:=ℝ)).mpr f1
    push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at fee
    change _ ≤ (b.inverseFee:ℝ)/feeScale
    convert fee using 1 <;> dsimp [factor, price,cap,u,a,z,J] <;> push_cast <;> ring
  | fourthRoot =>
    have fee := (Rat.cast_le (K:=ℝ)).mpr f2
    push_cast only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] at fee
    change _ ≤ (b.fourthFee:ℝ)/feeScale
    convert fee using 1 <;> dsimp [factor,price,cap,v,a,z,J] <;> push_cast <;> ring

theorem frequencyMoments_checked (K : ℕ) (bs : List FrequencyBin) (p : FrequencyPower)
    (ok : checkBins K 1 bs = true) :
    ∑ k ∈ Icc 1 K, gridTerm p K k ≤ (((bs.map (fun b => b.fee p)).sum : ℕ) : ℝ)/feeScale := by
  have go (L : List FrequencyBin) (i : ℕ) (ck : checkBins K i L = true) :
      i ≤ K+1 ∧ ∑ k ∈ Ico i (K+1), gridTerm p K k ≤
        (((L.map (fun b => b.fee p)).sum : ℕ) : ℝ)/feeScale := by
    induction L generalizing i with
    | nil =>
      have eq := of_decide_eq_true ck
      change i = K+1 at eq
      subst i
      simp
    | cons b L ih =>
      simp only [checkBins,Bool.and_eq_true] at ck
      obtain ⟨valid, rest⟩ := ck
      have is : i < b.stop := (of_decide_eq_true valid).2.1
      obtain ⟨stopK, rem⟩ := ih b.stop rest
      refine ⟨is.le.trans stopK, ?_⟩
      rw [← sum_Ico_consecutive _ is.le stopK]
      apply (add_le_add (band_sound K i b p valid) rem).trans_eq
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
  simpa only [Ico_add_one_right_eq_Icc] using (go bs 1 ok).2

#print axioms frequencyMoments_checked
#print axioms moments_one
end
end LegendreP2.Proofs.H28
