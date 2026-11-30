import LegendreP2.Skeleton.Low

/-! S9 §4. A term indexed by a marked prime p and an odd sieve divisor d
selects the residue pd modulo 2pd. This also covers p dividing d. Sum the
signed main terms and charge the absolute discrepancy before normalising. -/

namespace LegendreP2.Proofs.G23
open LegendreP2.Skeleton Finset
noncomputable section

theorem trapezoid_nonneg (n m : ℕ) (δ : ℝ) : 0 ≤ windowWeight n δ m := by
  unfold windowWeight
  split
  · split
    · norm_num
    · exact le_max_left _ _
  · exact le_rfl

theorem weighted_mono (n : ℕ) (δ : ℝ) (f g : ℕ → ℝ)
    (h : ∀ m ∈ squareWindow n, f m ≤ g m) :
    weightedTotal n δ f ≤ weightedTotal n δ g := by
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm) (trapezoid_nonneg n m δ)

def oddClass (p d m : ℕ) : ℝ := if m % (2*(p*d)) = p*d then 1 else 0

theorem mem_oddClass_iff (a m : ℕ) (ha : 0 < a) :
    m % (2*a) = a ↔ a ∣ m ∧ Odd (m/a) := by
  constructor
  · intro hr
    have he := Nat.mod_add_div m (2*a)
    rw [hr] at he
    have hm : m = a*(2*(m/(2*a))+1) := he.symm.trans (by ring)
    obtain ⟨k, hk⟩ : ∃ k, m = a*(2*k+1) := ⟨_, hm⟩
    rw [hk, Nat.mul_div_cancel_left _ ha]
    exact ⟨dvd_mul_right _ _, ⟨k, rfl⟩⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    rw [Nat.mul_div_cancel_left _ ha] at hk
    obtain ⟨j, rfl⟩ := hk
    rw [show a*(2*j+1) = a+(2*a)*j by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

def divisorTarget (p : ℕ) (Z : ℝ) (m : ℕ) : ℝ :=
  if p ∣ m then siftIndicator (m/p) Z else 0

def polyDensity (p : ℕ) (ds : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ ds, w d / (2*((p*d : ℕ) : ℝ))

def polyFee (n : ℕ) (δ : ℝ) (p : ℕ) (ds : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ ds, |w d| * min 1 ((2*((p*d : ℕ) : ℝ))/(4*δ*(2*n)))

theorem oddPolynomial_lower (residue : type_of% residue_mass)
    (smooth : type_of% lattice_smooth) (n p : ℕ) (δ Z : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hδ : 0 < δ ∧ δ ≤ 1/2)
    (ds : Finset ℕ) (w : ℕ → ℝ) (hd : ∀ d ∈ ds, 0 < d)
    (hminor : ∀ m ∈ squareWindow n,
      (∑ d ∈ ds, w d * oddClass p d m) ≤ divisorTarget p Z m) :
    (1-δ)*(2*n) * polyDensity p ds w - polyFee n δ p ds w ≤
      weightedTotal n δ (divisorTarget p Z) := by
  have hterm (d : ℕ) (hmem : d ∈ ds) :
      (1-δ)*(2*n)*(w d/(2*((p*d : ℕ) : ℝ))) -
        |w d| * min 1 ((2*((p*d : ℕ) : ℝ))/(4*δ*(2*n))) ≤
      w d * weightedTotal n δ (oddClass p d) := by
    have ha : 0 < p*d := Nat.mul_pos hp (hd d hmem)
    have hm := residue n (2*(p*d)) (p*d) δ hn (by omega) (by omega) ⟨hδ.1.le,hδ.2⟩
    change weightedTotal n δ (oddClass p d) = _ at hm
    rw [hm, show ((2*(p*d) : ℕ) : ℝ) = 2*((p*d : ℕ) : ℝ) by
      rw [Nat.cast_mul, Nat.cast_ofNat]]
    have he := smooth ((n:ℝ)^2) (2*n) (2*((p*d : ℕ) : ℝ))
      (-((p*d : ℕ) : ℝ)/(2*((p*d : ℕ) : ℝ))) δ (by positivity) (by positivity) hδ
    have habs := mul_le_mul_of_nonneg_left he (abs_nonneg (w d))
    rw [← abs_mul] at habs
    have hlow := (abs_le.mp habs).1
    rw [mul_add, sub_eq_add_neg]
    exact add_le_add (le_of_eq (by ring)) hlow
  calc
    _ = ∑ d ∈ ds, ((1-δ)*(2*n)*(w d/(2*((p*d : ℕ) : ℝ))) -
        |w d| * min 1 ((2*((p*d : ℕ) : ℝ))/(4*δ*(2*n)))) := by
          rw [sum_sub_distrib, polyDensity, polyFee, mul_sum]
    _ ≤ ∑ d ∈ ds, w d * weightedTotal n δ (oddClass p d) := sum_le_sum hterm
    _ = weightedTotal n δ (fun m => ∑ d ∈ ds, w d * oddClass p d m) := by
      simp only [weightedTotal, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ _ := weighted_mono n δ _ _ hminor

end
end LegendreP2.Proofs.G23
