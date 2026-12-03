import PrimeAlternative.LcmSource.DeepBox
import LegendreP2.Proofs.H28.LcmNormData
import LegendreP2.Proofs.H25.WheelSquareAPI
import LegendreP2.Proofs.G12.Support
import LegendreP2.Proofs.G28.OddDyadic

namespace PrimeAlternative.MovingLcm
open Finset Real LegendreP2.Skeleton LegendreP2.Proofs H28 G28
noncomputable section

theorem poly_scale {a y z : ℝ} (zp : 1≤z) (ap : 0≤a) (yp : 0≤y) (cap : y≤z*a) :
    deepPoly 8 y ≤ z^8*deepPoly 8 a := by
  unfold deepPoly
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have ib : i≤8 := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have m := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤8/35) yp)
    (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤8/35)) i
  rw [show 8/35*(z*a)=z*(8/35*a) by ring,mul_pow z] at m
  have up := pow_le_pow_right₀ zp ib
  have price := m.trans (mul_le_mul_of_nonneg_right up (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8/35) ap) i))
  have pay := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right price (by positivity : 0≤(i.factorial:ℝ)))
    (by positivity : 0≤((8:ℕ).choose i:ℝ))
  convert pay using 1 <;> ring

theorem deep_scaled (R C : ℝ) (r : 1<R) (z : ℝ) (zp : 1≤z) (top height : ℚ)
    (ap : 0≤top) (hp : 0≤height) (bound : R^2≤exp (z*top))
    (quote : (559/10:ℚ)*rationalPoly 8 top ≤ height^2) (j : ℕ) (T : Finset ℕ)
    (box : ∀ m∈T, m∈lcmSupport (gramSupport R C) ∧ R^2/2^j/2 < (m:ℝ) ∧ (m:ℝ)≤R^2/2^j) :
    (∑ m∈T,(lcmCoeff (gramSupport R C) (selbergCoeff (gramSupport R C)) m)^2) ≤
      (z^4*(height:ℝ))^2*oddBoxTop (R^2) j := by
  let S:=gramSupport R C
  have cl:=G12.support_divClosed (C:=C) r
  have unit:=(H25.squareAPI.optimal S cl).2.1
  have za : 0≤z := zero_le_one.trans zp
  have a0 := (Rat.cast_nonneg (K:=ℝ)).mpr ap
  have size (n : ℕ) (hn : n∈S) : (n:ℝ)<R := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hn).1)
  have aim := deepLcmBox S T cl R j (z*top) r size unit (mul_nonneg za a0)
    ((div_le_self (sq_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans bound) box
  have base : (deepWheelCap:ℝ)*deepPoly 8 top ≤ (height:ℝ)^2 := by
    simpa only [deepWheelCap,deepPoly,rationalPoly,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,
      Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr quote
  have big := poly_scale zp a0 (mul_nonneg za a0) (le_refl (z*top))
  have cost : (deepWheelCap:ℝ)*deepPoly 8 (z*top) ≤ (z^4*(height:ℝ))^2 := by
    have q0 : 0≤(deepWheelCap:ℝ) := by norm_num [deepWheelCap]
    nlinarith only [mul_le_mul_of_nonneg_left big q0,mul_le_mul_of_nonneg_left base (pow_nonneg za 8)]
  exact aim.trans ((mul_le_mul_of_nonneg_left cost (by positivity)).trans_eq (mul_comm ..))

#print axioms deep_scaled
end
end PrimeAlternative.MovingLcm

