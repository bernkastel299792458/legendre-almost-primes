import LegendreP2.Proofs.H28.PrimeProductSplit
import PrimeAlternative.LcmSource.DeepPolynomial
import LegendreP2.Proofs.H28.DeepWheelData
import LegendreP2.Proofs.G14.LcmBox

/-! S7 EXTENSION_PROOF, deep boxes. The polynomial is evaluated at the
logarithm of this box's upper endpoint. All squarefree weights are retained. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem deepNine (T : Finset ℕ) (X y : ℝ) (x0 : 0 ≤ X) (y0 : 0 ≤ y)
    (xy : X ≤ Real.exp y) (box : ∀ m ∈ T, Squarefree m ∧ (m:ℝ) ≤ X) :
    (∑ m ∈ T, (9:ℝ)^m.primeFactors.card) ≤ X*((deepWheelCap:ℝ)*deepPoly 8 y) := by
  let N := ⌊X⌋₊
  let P := largePrimes N
  let W := fun m => wheelMix deepWheelWeight m*primeProduct (fun _ => (8:ℝ)) P m
  have inc : T ⊆ Icc 1 N := fun m hm => mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (box m hm).1.ne_zero,Nat.le_floor (box m hm).2⟩
  have eq (m : ℕ) (hm : m ∈ T) : (9:ℝ)^m.primeFactors.card = W m := by
    obtain ⟨sq,ub⟩ := box m hm
    have s := factorSplit (fun _ => (9:ℝ)) (Nat.pos_of_ne_zero sq.ne_zero) (Nat.le_floor ub)
    have w : (deepWheelWeight (m.gcd 210):ℝ) = (9:ℝ)^(m.gcd 210).primeFactors.card := by
      exact_mod_cast deepWeight_value (m.gcd 210) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩)
    dsimp only [W,P,N]
    rw [wheelMix_value _ _ sq,w]
    simpa only [prod_const,show (9:ℝ)-1=8 by norm_num] using s
  have pos (m : ℕ) : 0 ≤ W m := by
    apply mul_nonneg
    · apply sum_nonneg
      intro d hd
      have w : 0 ≤ (deepWheelWeight d:ℝ) := by exact_mod_cast deepWeight_nonneg d hd
      have v : 0 ≤ G15.wheelValue 0 d m := by unfold G15.wheelValue; split <;> simp [weight_pos]
      exact mul_nonneg (div_nonneg w (weight_pos 0 d)) v
    · apply prod_nonneg
      intro p hp
      split <;> norm_num
  have cap : 0 ≤ deepWheelCap := by decide +kernel
  have xp := Nat.floor_le x0
  have pay := primePowerPrefix deepWheelWeight deepWheelCap cap deepWheel_bound 8 P
    (fun p hp => ⟨(mem_filter.mp hp).2.1,
      (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2⟩) N y y0 (xp.trans xy)
  have poly : 0 ≤ deepPoly 8 y := sum_nonneg (fun _ _ => by positivity)
  calc
    _ = ∑ m ∈ T, W m := sum_congr rfl eq
    _ ≤ ∑ m ∈ Icc 1 N, W m := sum_le_sum_of_subset_of_nonneg inc (fun m _ _ => pos m)
    _ ≤ (deepWheelCap:ℝ)*N*deepPoly 8 y := by simpa [W,weightedPrefix] using pay
    _ ≤ (deepWheelCap:ℝ)*X*deepPoly 8 y := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left xp (by exact_mod_cast cap)) poly
    _ = _ := by ring

theorem deepLcmBox (S T : Finset ℕ) (closed : divClosed S) (R : ℝ) (j : ℕ) (y : ℝ)
    (r : 1 < R) (size : ∀ n ∈ S, (n:ℝ) < R)
    (unit : ∀ n ∈ S, |selbergCoeff S n| ≤ 1) (y0 : 0 ≤ y) (bound : R^2/2^j ≤ Real.exp y)
    (box : ∀ m ∈ T, m ∈ lcmSupport S ∧ R^2/2^j/2 < (m:ℝ) ∧ (m:ℝ) ≤ R^2/2^j) :
    (∑ m ∈ T, (lcmCoeff S (selbergCoeff S) m)^2) ≤ (R^2/2^j)*((deepWheelCap:ℝ)*deepPoly 8 y) := by
  apply le_trans _ (deepNine T _ y (by positivity) y0 bound (fun m hm =>
    ⟨G14.lcmSupport_squarefree closed (box m hm).1,(box m hm).2.2⟩))
  apply sum_le_sum
  intro m hm
  simpa only [one_pow,one_mul] using G14.box_coefficient_sq S closed R 1 j m r size
    zero_le_one (fun n hn _ => unit n hn) (box m hm).2.1

#print axioms deepNine
#print axioms deepLcmBox
end
end LegendreP2.Proofs.H28
