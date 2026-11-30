import LegendreP2.Proofs.G27.TightWindow

/-! S5 MAIN_S5, S7 EXTENSION_PROOF §4, S8 SMOOTH_PROOF. An odd
multiple of an odd tree modulus in the quotient by the mark is one
residue modulo twice the product. The mark can divide the tree modulus. -/

noncomputable section
namespace LegendreP2.Proofs.G27
open LegendreP2.Skeleton Finset

theorem oddQuotient_residue (m p d : ℕ) (hp : 0 < p) (hd : Odd d) :
    (p ∣ m ∧ Odd (m / p) ∧ d ∣ m / p) ↔
      m % (2 * (p * d)) = p * d := by
  have hdpos : 0 < d := by obtain ⟨k, hk⟩ := hd; omega
  have hpd : 0 < p*d := Nat.mul_pos hp hdpos
  constructor
  · rintro ⟨hpm, ho, ⟨k, hk⟩⟩
    rw [hk] at ho
    obtain ⟨j, hj⟩ := (Nat.odd_mul.mp ho).2
    apply Nat.mod_eq_iff.mpr <| Or.inr ⟨by omega, j, ?_⟩
    calc
      m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
      _ = _ := by rw [hk, hj]; ring
  · intro hm
    obtain h | ⟨_, j, hj⟩ := Nat.mod_eq_iff.mp hm
    · omega
    · have he : m = p * (d * (2*j+1)) := by rw [hj]; ring
      rw [he, Nat.mul_div_cancel_left _ hp]
      exact ⟨dvd_mul_right p _, hd.mul ⟨j, rfl⟩, dvd_mul_right d _⟩

theorem oddQuotient_mass (residue : type_of% residue_mass) (n p d : ℕ) (δ : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hd : Odd d) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    weightedTotal n δ (fun m => if p ∣ m ∧ Odd (m/p) ∧ d ∣ m/p then 1 else 0) =
      (1-δ)*(2*n)/(2*((p:ℝ)*d)) +
        latticeError ((n:ℝ)^2) (2*n) (2*((p:ℝ)*d)) (-(1/2)) δ := by
  have hdpos : 0 < d := by obtain ⟨j,hj⟩ := hd; omega
  have hpd := Nat.mul_pos hp hdpos
  have h := residue n (2*(p*d)) (p*d) δ hn (by omega) (by omega) hδ
  simp_rw [oddQuotient_residue _ _ _ hp hd]
  push_cast at h
  have hoff : -((p:ℝ)*d)/(2*((p:ℝ)*d)) = -(1/2) := by
    field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hdpos.ne']
  rw [hoff] at h
  exact h

/-- Signed discrepancy left after projecting a fixed tree onto odd lattices.
The phase is the same for every subset, including the empty one. -/
def treeLatticeError (side : TreeSide) (n : ℕ) (δ : ℝ) (p : ℕ) (b : ℝ)
    (tags : ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑ S ∈ (oddPrimes b).powerset, subsetCoeff side tags Y S *
    latticeError ((n:ℝ)^2) (2*n) (2*((p:ℝ)*(∏ q ∈ S, (q:ℝ)))) (-(1/2)) δ

/-- This expansion applies to both signed trees and every tag function. -/
theorem quotientTree_expansion (residue : type_of% residue_mass) (side : TreeSide)
    (n : ℕ) (δ : ℝ) (p : ℕ) (b : ℝ) (tags : ℕ → ℝ) (Y : ℝ)
    (hn : 0 < n) (hp : 0 < p) (hδ : 0 ≤ δ ∧ δ ≤ 1/2) :
    quotientTree side n δ p b tags Y =
    (1-δ)*(2*n)/(2*(p:ℝ)) * densityMain side (oddPrimes b) tags Y +
      treeLatticeError side n δ p b tags Y := by
  classical
  let P := oddPrimes b
  let c := subsetCoeff side tags Y
  let d (S : Finset ℕ) := ∏ q ∈ S, q
  let hit (S : Finset ℕ) (m : ℕ) : ℝ :=
    if p ∣ m ∧ Odd (m/p) ∧ d S ∣ m/p then 1 else 0
  have hpoint (m : ℕ) :
      (if p ∣ m ∧ Odd (m/p) then treeAt side P tags Y (m/p) else 0) =
        ∑ S ∈ P.powerset, c S * hit S m := by
    by_cases h : p ∣ m ∧ Odd (m/p)
    · rw [ite_eq_left h]
      unfold treeAt
      apply sum_congr rfl
      intro S _
      change (if d S ∣ m/p then c S else 0) = c S * hit S m
      by_cases hdiv : d S ∣ m/p <;> simp [hit, h.1, h.2, hdiv]
    · simp [hit, ← and_assoc, h]
  calc
    _ = ∑ S ∈ P.powerset, c S * weightedTotal n δ (hit S) := by
      change weightedTotal n δ (fun m => if p ∣ m ∧ Odd (m/p) then
        treeAt side P tags Y (m/p) else 0) = _
      simp only [weightedTotal, hpoint, Finset.mul_sum]
      rw [Finset.sum_comm (s := squareWindow n)]
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro m hm
      ring
    _ = _ := by
      unfold densityMain treeLatticeError
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro S hS
      have hs : S ⊆ P := mem_powerset.mp hS
      have hodd : Odd (d S) := Finset.prod_induction _ Odd
        (fun _ _ => Odd.mul) odd_one fun q hq =>
          let hq' := (Finset.mem_filter.mp (hs hq)).2
          hq'.1.odd_of_ne_two (by omega)
      have h := oddQuotient_mass residue n p (d S) δ hn hp hodd hδ
      change weightedTotal n δ (hit S) = _ at h
      rw [h]
      have hcast : ((d S : ℕ) : ℝ) = ∏ q ∈ S, (q:ℝ) := by simp [d]
      rw [hcast]
      change c S * (_ + _) = _ * (c S / _) + c S * _
      ring

end LegendreP2.Proofs.G27
