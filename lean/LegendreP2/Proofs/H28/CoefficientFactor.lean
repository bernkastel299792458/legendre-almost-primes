import LegendreP2.Proofs.G28.SquarePrice
import LegendreP2.Proofs.G13.G2b

/-! S7 JOINT_PROOF. Complementary totient sum for every individual
Selberg coefficient. Coprimality is retained after scaling a divisor. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton Finset
noncomputable section

theorem coefficientFactor (R C : ℝ) (p : ℕ) (hp : 0 < p) (hR : 1 < R) :
    |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) ≤
      (p:ℝ)/(p.totient:ℝ)*gram ((gramSupport (R/p) C).filter (p.Coprime ·)) := by
  classical
  let S := gramSupport R C
  let T := S.filter (p ∣ ·)
  let B := (gramSupport (R/p) C).filter (p.Coprime ·)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have phip : (0:ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have gp : 0 < gram S := by
    apply sum_pos' (fun _ _ => by positivity)
    refine ⟨1,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by simpa using hR)),
      by decide,squarefree_one,?_⟩,by simp⟩
    simp
  have divisor (d : ℕ) (hd : d ∈ T) : d/p ∈ B ∧
      (d.totient:ℝ) = (p.totient:ℝ)*(d/p).totient := by
    obtain ⟨sd,div⟩ := mem_filter.mp hd
    obtain ⟨rg,hd0,sq,cut⟩ := mem_filter.mp sd
    have product := Nat.mul_div_cancel' div
    have eq : (p:ℝ)*(d/p:ℕ) = d := by exact_mod_cast product
    have small : ((d/p:ℕ):ℝ)<R/p := (lt_div_iff₀ pp).mpr (by
      rw [mul_comm,eq]; exact Nat.lt_ceil.mp (mem_range.mp rg))
    have dd := Nat.div_dvd_of_dvd div
    have cop := Nat.coprime_of_squarefree_mul (product.symm ▸ sq)
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr small),
      Nat.div_pos (Nat.le_of_dvd hd0 div) hp,sq.squarefree_of_dvd dd,
      fun a ha => cut a (Nat.primeFactors_mono dd hd0.ne' ha)⟩,cop⟩,?_⟩
    conv_lhs => rw [← product,Nat.totient_mul cop]
    push_cast
    rfl
  have sumcap : (∑ d ∈ T, (d.totient:ℝ)⁻¹) ≤ gram B / (p.totient:ℝ) := by
    calc
      _ = (∑ d ∈ T, ((d/p).totient:ℝ)⁻¹)/(p.totient:ℝ) := by
        rw [sum_div]
        apply sum_congr rfl
        intro d hd
        rw [(divisor d hd).2,mul_inv_rev,div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ phip.le
        apply sum_le_sum_of_injOn (fun d => d/p)
        · intro i hi j hj same
          exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
            ((congrArg (p*·) same).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
        · exact image_subset_iff.mpr (fun d hd => (divisor d hd).1)
        · intro _ _; exact le_rfl
        · intros; positivity
  have mu {d : ℕ} (sd : Squarefree d) : |(ArithmeticFunction.moebius d:ℝ)| = 1 := by
    rw [← Int.cast_abs,ArithmeticFunction.abs_moebius_eq_one_of_squarefree sd,Int.cast_one]
  change |selbergCoeff S p| * gram S ≤ _
  rw [selbergCoeff,abs_mul,abs_of_pos pp,mul_assoc]
  calc
    _ ≤ (p:ℝ)*((∑ d ∈ T, |(ArithmeticFunction.moebius (d/p):ℝ)*ArithmeticFunction.moebius d /
        (gram S*d.totient)|)*gram S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) gp.le) pp.le
    _ = (p:ℝ)*∑ d ∈ T, (d.totient:ℝ)⁻¹ := by
      rw [sum_mul]
      congr 1
      apply sum_congr rfl
      intro d hd
      obtain ⟨ins,div⟩ := mem_filter.mp hd
      obtain ⟨_,hd0,sq,_⟩ := mem_filter.mp ins
      have ph : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
      rw [abs_div,abs_mul,mu sq,mu (sq.squarefree_of_dvd (Nat.div_dvd_of_dvd div)),
        abs_of_pos (mul_pos gp ph),one_mul]
      field_simp
    _ ≤ _ := by simpa [B,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left sumcap pp.le

#print axioms coefficientFactor
end
end LegendreP2.Proofs.H28
