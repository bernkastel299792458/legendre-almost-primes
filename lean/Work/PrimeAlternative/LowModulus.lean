import PrimeAlternative.LcmMass
import PrimeAlternative.PhysicalAC
import LegendreP2.Proofs.G12.Support

namespace PrimeAlternative.PhysicalAC
open Real Finset LegendreP2.Skeleton LegendreP2.Proofs G28
noncomputable section

def low {ι : Type*} (a : HardSignal ι) (Y : ℝ) := part a (fun i => a.modulus i ≤ Y)
def high {ι : Type*} (a : HardSignal ι) (Y : ℝ) := part a (fun i => ¬ a.modulus i ≤ Y)

theorem rankin_mass (Q S : Finset ℕ) (w : ℕ → ℝ) {Y : ℝ} (y0 : 0 ≤ Y) {N : ℕ}
    (hS : S ⊆ Icc 1 N) (qp : ∀ q ∈ Q, 0 < q)
    (wgt : ∀ q ∈ Q, |w q| ≤ 1) (c : ∀ d ∈ S, |selbergCoeff S d| ≤ 1) :
    mass (low (tripleSignal Q S w) Y) ≤ Y*(∑ q ∈ Q,(q:ℝ)⁻¹)*(1+log N)^3 := by
  let a := tripleSignal Q S w
  let s := a.support.filter (fun i => a.modulus i ≤ Y)
  let f := fun i : ℕ × ℕ × ℕ => Y*(i.1:ℝ)⁻¹*((Nat.lcm i.2.1 i.2.2:ℕ):ℝ)⁻¹
  have hprice (i : ℕ × ℕ × ℕ) (hi : i ∈ s) : |a.weight i| ≤ f i := by
    obtain ⟨hs,cut⟩ := mem_filter.mp hi
    obtain ⟨hq,hp⟩ := mem_product.mp hs
    obtain ⟨hd,he⟩ := mem_product.mp hp
    have cap : |a.weight i| ≤ 1 := by
      change |w i.1*(selbergCoeff S i.2.1*selbergCoeff S i.2.2)| ≤ 1
      simp only [abs_mul]
      exact mul_le_one₀ (wgt _ hq) (by positivity) (mul_le_one₀ (c _ hd) (abs_nonneg _) (c _ he))
    have posq : 0 < (i.1:ℝ) := by exact_mod_cast qp i.1 hq
    have posl : 0 < ((Nat.lcm i.2.1 i.2.2:ℕ):ℝ) := by
      exact_mod_cast Nat.lcm_pos (mem_Icc.mp (hS hd)).1 (mem_Icc.mp (hS he)).1
    apply cap.trans
    dsimp [f]
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div]
    exact (one_le_div (mul_pos posq posl)).mpr cut
  have never (i : ℕ × ℕ × ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  have all : (∑ i ∈ s,f i) ≤ ∑ i ∈ a.support,f i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => never i)
  have eq : ∑ t ∈ Q ×ˢ (S ×ˢ S), f t =
      (Y*(∑ q ∈ Q,(q:ℝ)⁻¹))*(∑ d ∈ S ×ˢ S, ((Nat.lcm d.1 d.2:ℕ):ℝ)⁻¹) := by
    rw [sum_product]
    simp only [f,← mul_sum,← sum_mul]
  apply ((sum_le_sum hprice).trans all).trans
  rw [show a.support=Q ×ˢ (S ×ˢ S) from rfl,eq]
  exact mul_le_mul_of_nonneg_left (LcmMass.inverse hS) (mul_nonneg y0 (sum_nonneg fun _ _ => by positivity))

#print axioms rankin_mass
end
end PrimeAlternative.PhysicalAC

