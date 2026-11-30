import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Primes.Normalization
import LegendreP2.Primes.ProductGamma
import LegendreP2.Interval.Exp

/-! S7 [339,340]. Quantitative normalization of the actual odd Euler product
at all the root and marked sieve endpoints. The 23-tier error gives enough
room to round the two factors outwards uniformly on this row. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

-- The floor and ceiling descriptions agree also at a prime endpoint (G08).
private theorem samePrimes (x : ℝ) : LegendreInputs.primesLT x = LegendreP2.primesLT x := by
  ext p
  simp only [LegendreInputs.primesLT, Nat.primesBelow, LegendreP2.primesLT,
    LegendreP2.primesLE, mem_filter, mem_range, Nat.lt_ceil, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨Nat.le_floor hlt.le, hp⟩, hlt⟩
  · rintro ⟨⟨_, hp⟩, hlt⟩
    exact ⟨hlt, hp⟩

private theorem oddProduct {x : ℝ} (hx : 2 < x) : oddEuler x = 2 * LegendreP2.V x := by
  rw [← Primes.oddV_eq hx]
  have hs : oddPrimes x = (LegendreP2.primesLT x).erase 2 := by
    rw [← samePrimes]
    ext p
    simp only [oddPrimes, LegendreInputs.primesLT, Nat.primesBelow, mem_filter,
      mem_erase, mem_range]
    constructor
    · rintro ⟨h, hp, ho⟩
      exact ⟨ho.ne', h, hp⟩
    · rintro ⟨hne, h, hp⟩
      exact ⟨h, hp, lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩
  simp only [oddEuler, Primes.oddV, hs, one_div]

theorem tightEulerBounds (pe : LegendreInputs.PrimeEstimates) {z : ℝ}
    (hz : 28 ≤ Real.log z) (hz0 : 0 < z) :
    1.1228 ≤ Real.log z * oddEuler z ∧ Real.log z * oddEuler z ≤ 1.1230 := by
  have he := (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log hz0)
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlarge : (10000000 : ℝ) ≤ z := by
    apply le_trans _ he
    calc
      (10000000:ℝ) ≤ 2^28 := by norm_num
      _ ≤ (Real.exp 1)^28 := pow_le_pow_left₀ (by norm_num) he2 _
      _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
  have hraw := pe.h23 z ((Real.exp_le_exp.mpr (by norm_num : (23:ℝ) ≤ 28)).trans he)
  have hpr : LegendreInputs.Hleft z = LegendreP2.Hleft z := by
    simp only [LegendreInputs.Hleft, LegendreP2.Hleft, samePrimes]
  rw [hpr] at hraw
  change |LegendreP2.Hleft z - (Real.log (Real.log z) + LegendreP2.mertensConstant)| ≤ _ at hraw
  have hE : |LegendreP2.Hleft z - Real.log (Real.log z) - LegendreP2.mertensConstant| ≤
      1/100000 := by
    rw [sub_sub]
    apply hraw.trans
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < Real.log z) 3)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 28) hz 3]
  obtain ⟨hl, hu⟩ := Primes.productNorm_enclosure (by linarith : 1 < z) hE
  have htail : 1/(2*(z-1)) ≤ (1/1000000:ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have eupper : Real.exp (11/1000000) ≤ 1.00002 := by
    have q : (LegendreP2.Interval.expPoint 16 (11/1000000)).hi ≤ 100002/100000 := by decide +kernel
    have h := (LegendreP2.Interval.expPoint_sound 16 (11/1000000)).2.trans (Rat.cast_le.mpr q)
    norm_num at h ⊢
    exact h
  have hbu : LegendreP2.productNorm z ≤ 1.00002 :=
    (hu.trans (Real.exp_le_exp.mpr (by linarith only [htail]))).trans eupper
  have hbl := (Real.add_one_le_exp (-(1/100000:ℝ))).trans hl
  have hpositive := mul_nonneg (by linarith : 0 ≤ Real.log z) (Primes.V_pos z).le
  obtain ⟨hg₀,hg₁⟩ := Primes.exp_euler_bounds
  rw [oddProduct (by linarith)]
  unfold LegendreP2.productNorm at hbl hbu
  constructor
  · nlinarith only [hbl, mul_le_mul_of_nonneg_right hg₁ hpositive]
  · nlinarith only [hbu, mul_le_mul_of_nonneg_right hg₀ hpositive]

end LegendreP2.Proofs.G27
