import Mertens.GammaRefined
import LegendreP2.Primes.ProductCore
import LegendreP2.Primes.Count
import LegendreP2.Proofs.G03.ThresholdCountRows

namespace DusartWork
open LegendreP2 LegendreP2.Primes Finset Real

noncomputable def primitive (n : ℕ) : ℝ := 1/(2*(n:ℝ))
noncomputable def weight (n : ℕ) : ℝ := 1/(2*((n:ℝ)-1)*n)

theorem weightStep (k : ℕ) (hk : 0 < k) :
    weight (k+1) = primitive k - primitive (k+1) := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [primitive, weight, Nat.cast_add_one, add_sub_cancel_right]
  field_simp
  ring

theorem weightDown (k : ℕ) (hk : 2 ≤ k) : weight (k+1) ≤ weight k := by
  have h : 1 < (k:ℝ) := by exact_mod_cast hk
  simp only [weight, Nat.cast_add_one, add_sub_cancel_right]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem correctionJump (k : ℕ) (hk : 2 ≤ k) :
    primeCorrection (k+1) ≤ ((Nat.primeCounting (k+1):ℝ)-Nat.primeCounting k)*weight (k+1) := by
  have cnt : Nat.primeCounting (k+1) = Nat.primeCounting k + if (k+1).Prime then 1 else 0 :=
    Nat.count_succ _ _
  by_cases p : (k+1).Prime
  · simp only [primeCorrection, p, if_true, cnt, Nat.cast_add_one, add_sub_cancel_left, one_mul]
    have h0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h := (logStep k h0).2
    have he : 1-((k:ℝ)+1)⁻¹ = k/(k+1) := by field_simp; ring
    rw [he, Real.log_div h0.ne' (by positivity)]
    rw [weightStep k (by omega)]
    simp only [primitive, Nat.cast_add_one, one_div, mul_inv_rev] at h ⊢
    linarith only [h]
  · simp [primeCorrection, p, cnt]

/-- Abel summation with an explicit initial prime count. -/
theorem correctionTail_linear (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (ha : 0 ≤ a)
    (cap : ∀ k : ℕ, N ≤ k → (Nat.primeCounting k:ℝ) ≤ a*k) :
    (∑' i : ℕ, primeCorrection (N+i+1)) ≤
      (a*N - Nat.primeCounting N)*weight N + a*primitive N := by
  have hpartial (m : ℕ) :
      (∑ i ∈ range m, primeCorrection (N+i+1)) +
          (a*(N+m:ℕ)-Nat.primeCounting (N+m))*weight (N+m) ≤
        (a*N-Nat.primeCounting N)*weight N + a*(primitive N-primitive (N+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let k := N+m
      have hk : N ≤ k := Nat.le_add_right ..
      have hmon := mul_le_mul_of_nonneg_left (weightDown k (hN.trans hk))
        (sub_nonneg.mpr (cap k hk))
      have jump := correctionJump k (hN.trans hk)
      have fee := congrArg (a * ·) (weightStep k (by omega))
      rw [sum_range_succ]
      change _ + primeCorrection (k+1) + (a*((k+1:ℕ):ℝ)-Nat.primeCounting (k+1))*weight (k+1) ≤
        _ + a*(primitive N - primitive (k+1))
      change _ + (a*(k:ℝ) - Nat.primeCounting k)*weight k ≤
        _ + a*(primitive N - primitive k) at ih
      push_cast only [Nat.cast_add_one] 
      linarith only [ih,hmon,jump,fee]
  apply Real.tsum_le_of_sum_range_le (fun _ => primeCorrection_nonneg _)
  intro m
  have h := hpartial m
  have hk : N ≤ N+m := Nat.le_add_right ..
  have pos : 1 < ((N+m:ℕ):ℝ) := by exact_mod_cast hN.trans hk
  have w : 0 ≤ weight (N+m) := by unfold weight; positivity
  have p : 0 ≤ primitive (N+m) := by unfold primitive; positivity
  have a1 := mul_nonneg (sub_nonneg.mpr (cap _ hk)) w
  have a2 := mul_nonneg ha p
  linarith only [h,a1,a2]

theorem thresholdCorrection :
    primeCorrectionTail 2278384 ≤ (24:ℝ)/1000000000 := by
  have logLower : (14:ℝ) < log 2278383 := by interval_cert 32 16
  have cap (k : ℕ) (hk : 2278383 ≤ k) : (Nat.primeCounting k:ℝ) ≤ 9/100 * k := by
    have hk' : (2278383:ℝ) ≤ k := by exact_mod_cast hk
    have hl := logLower.trans_le (Real.log_le_log (by norm_num) hk')
    have count := primeCountUpper (k:ℝ) (by linarith)
    rw [Nat.floor_natCast] at count
    have prod := (lt_div_iff₀ (by linarith : 0 < log k)).mp count
    have hc : (0:ℝ) ≤ Nat.primeCounting k := Nat.cast_nonneg _
    nlinarith only [prod, mul_nonneg hc (sub_nonneg.mpr hl.le)]
  have h := correctionTail_linear 2278383 (by norm_num) (9/100) (by norm_num) cap
  rw [LegendreP2.Proofs.G03.thresholdPrimeCount] at h
  have same : primeCorrectionTail 2278384 = ∑' i : ℕ, primeCorrection (2278383+i+1) := by
    unfold primeCorrectionTail
    congr 1
    funext i
    congr 1
    norm_num
    omega
  rw [same]
  apply h.trans
  norm_num [weight,primitive]

#print axioms thresholdCorrection
end DusartWork

