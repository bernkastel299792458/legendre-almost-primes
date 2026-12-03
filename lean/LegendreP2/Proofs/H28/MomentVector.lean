import LegendreP2.Proofs.G15.Price

/-! S7 JOINT_PROOF §I. Sum the sixteen squarefree classes twice,
preserving the shared-prime discount before applying a numerical tariff. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G15 Finset
noncomputable section
namespace ModulusMass

abbrev D := (210:ℕ).divisors
def linear (d : ℕ) : ℚ := (122/121)*(10491/10000)*8/(35*d)*weightQ 0 d
def root (d : ℕ) : ℚ := (12/5)*(417/100)*53/35*weightQ 0 d
def discount (d e : ℕ) : ℚ := ∏ p ∈ (d.gcd e).primeFactors, discountQ 0 p
def paired (f g : ℕ → ℚ) := ∑ d ∈ D, ∑ e ∈ D, f d * g e * discount d e

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem rates : paired linear linear ≤ 1396/1000 ∧
    paired linear root + paired root linear ≤ 1408 ∧ paired root root ≤ 257234 ∧
    (∑ d ∈ D, linear d) ≤ 156/100 ∧ (∑ d ∈ D, root d) ≤ 1061 := by decide +kernel

def Bound (S : Finset ℕ) (x y : ℝ) : Prop :=
  ∀ d ∈ D, classMass S 0 d ≤ (linear d:ℝ)*x + (root d:ℝ)*y

private theorem massNN (S : Finset ℕ) (d : ℕ) : 0 ≤ classMass S 0 d := by
  apply sum_nonneg
  intro u _
  apply prod_nonneg
  intro p hp
  have pos : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  apply div_nonneg (by positivity) (by linarith)

theorem unsignedBound (S : Finset ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (caps : Bound S x y) :
    (∑ u ∈ S, classWeight 0 u) ≤ (156/100)*x + 1061*y := by
  have fibre (u : ℕ) (_ : u ∈ S) : u.gcd 210 ∈ D :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
  rw [← sum_fiberwise_of_maps_to fibre (fun u => classWeight 0 u)]
  apply (sum_le_sum caps).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← Rat.cast_sum, ← Rat.cast_sum]
  apply add_le_add
  · have h := Rat.cast_le (K := ℝ) |>.mpr rates.2.2.2.1
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
    exact mul_le_mul_of_nonneg_right (h.trans_eq (by norm_num)) hx
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast rates.2.2.2.2) hy

theorem signedBound (S : Finset ℕ) (closed : divClosed S) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (caps : Bound S x y) :
    (gram S)^2 * (∑ m ∈ lcmSupport S, |lcmCoeff S (selbergCoeff S) m|) ≤
      (1396/1000)*x^2 + 1408*(x*y) + 257234*y^2 := by
  have price := (G15.signed_moments S closed 0 (by decide)).trans (G15.wheel_classes S closed 0)
  simp only [pow_zero, one_mul] at price
  apply price.trans
  let F := fun d => (linear d:ℝ)*x + (root d:ℝ)*y
  have changeQ (d e : ℕ) : (discount d e:ℝ) = ∏ p ∈ (d.gcd e).primeFactors, sharedDiscount 0 p := by
    unfold discount discountQ sharedDiscount; push_cast; rfl
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, F d * F e * (discount d e : ℝ) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      rw [changeQ]
      apply mul_le_mul_of_nonneg_right (mul_le_mul (caps d hd) (caps e he) (massNN _ _) ((massNN _ _).trans (caps d hd)))
      apply prod_nonneg
      intro p hp
      have two : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have := sub_nonneg.mpr two
      unfold sharedDiscount; positivity
    _ = (paired linear linear:ℝ)*x^2 +
        ((paired linear root:ℝ)+(paired root linear:ℝ))*(x*y) +
        (paired root root:ℝ)*y^2 := by
      unfold paired
      push_cast
      simp only [add_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      dsimp [F]; ring
    _ ≤ _ := by
      have ha := Rat.cast_le (K := ℝ) |>.mpr rates.1
      norm_num only [Rat.cast_div, Rat.cast_ofNat] at ha
      have hb : (paired linear root:ℝ)+(paired root linear:ℝ) ≤ 1408 := by exact_mod_cast rates.2.1
      have hc : (paired root root:ℝ) ≤ 257234 := by exact_mod_cast rates.2.2.1
      have ha' : (paired linear linear:ℝ) ≤ 1396/1000 := ha.trans_eq (by norm_num)
      gcongr

end ModulusMass
#print axioms ModulusMass.signedBound
#print axioms ModulusMass.unsignedBound
end
end LegendreP2.Proofs.H28
