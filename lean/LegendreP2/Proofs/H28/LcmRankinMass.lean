import LegendreP2.Proofs.H28.LcmRankin
import Mathlib.Algebra.Order.Chebyshev

/-! S7 JOINT_PROOF §V, equation (3). The Rankin loss occurs once per
lcm fiber, before the two squared Selberg weights are separated. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G14 Finset
noncomputable section

private theorem filterGcd (a b : ℕ) (sa : Squarefree a) (sb : Squarefree b) :
    (a.lcm b).primeFactors.filter (fun p => p ∣ a ∧ p ∣ b) = (a.gcd b).primeFactors := by
  ext p
  have hm := Nat.lcm_ne_zero sa.ne_zero sb.ne_zero
  have hd : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left sa.ne_zero
  simp only [mem_filter,Nat.mem_primeFactors,Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hp,_,_⟩,both⟩
    exact ⟨hp,both,hd⟩
  · rintro ⟨hp,both,_⟩
    exact ⟨⟨hp,hp.dvd_lcm.mpr (.inl both.1),hm⟩,both⟩

private theorem gcdPower (a b : ℕ) (sa : Squarefree a) (sb : Squarefree b) (t : ℝ) :
    fiberProduct (a.lcm b) (fun p => (p:ℝ)^(-t)) (a,b) = ((a.gcd b:ℕ):ℝ)^(-t) := by
  unfold fiberProduct
  rw [← prod_filter,filterGcd _ _ sa sb,Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg i)]
  congr 1
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (sa.squarefree_of_dvd (Nat.gcd_dvd_left a b))]

private theorem colorsSubmul (a b : ℕ) (sa : Squarefree a) (sb : Squarefree b) (v : ℕ → ℝ)
    (vp : ∀ p, 0 ≤ v p) : lcmColors (a.lcm b) v ≤ lcmColors a v*lcmColors b v := by
  have union : (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors,mem_union]
    constructor
    · rintro ⟨pr,dvd,_⟩
      rcases pr.dvd_lcm.mp dvd with ha | hb
      · exact .inl ⟨pr,ha,sa.ne_zero⟩
      · exact .inr ⟨pr,hb,sb.ne_zero⟩
    · rintro (⟨pr,dvd,_⟩|⟨pr,dvd,_⟩)
      · exact ⟨pr,pr.dvd_lcm.mpr (.inl dvd),Nat.lcm_ne_zero sa.ne_zero sb.ne_zero⟩
      · exact ⟨pr,pr.dvd_lcm.mpr (.inr dvd),Nat.lcm_ne_zero sa.ne_zero sb.ne_zero⟩
  unfold lcmColors
  rw [union,← prod_union_inter]
  exact le_mul_of_one_le_right (prod_nonneg (fun i _ => by linarith [vp i]))
    (one_le_prod₀ (fun i _ => by linarith [vp i]))

private theorem rankinBoxGeometry (R B : ℝ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (r : 0 < R) (bp : 0 < B) (ar : (a:ℝ) < R) (br : (b:ℝ) < R)
    (box : R^2/B < ((a.lcm b:ℕ):ℝ)) :
    R/B < (a:ℝ) ∧ R/B < (b:ℝ) ∧ ((a.gcd b:ℕ):ℝ) < B := by
  have l0 : (0:ℝ)<(a.lcm b:ℕ) := by exact_mod_cast Nat.lcm_pos ha hb
  have c : ((a.gcd b:ℕ):ℝ)*((a.lcm b:ℕ):ℝ) = (a:ℝ)*b := by exact_mod_cast Nat.gcd_mul_lcm a b
  have lbound : ((a.lcm b:ℕ):ℝ) ≤ (a:ℝ)*b := by exact_mod_cast Nat.lcm_le_mul ha hb
  have h := (div_lt_iff₀ bp).mp box
  have ab := (div_lt_iff₀ bp).mp (box.trans_le lbound)
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have lab : (a:ℝ)*b < R^2 := by simpa only [pow_two] using mul_lt_mul ar br.le b0 r.le
  refine ⟨(div_lt_iff₀ bp).mpr ?_,(div_lt_iff₀ bp).mpr ?_,(lt_of_mul_lt_mul_right ?_ l0.le)⟩
  · apply (mul_lt_mul_iff_right₀ r).mp
    nlinarith only [ab,mul_nonneg (mul_nonneg a0.le bp.le) (sub_nonneg.mpr br.le)]
  · apply (mul_lt_mul_iff_right₀ r).mp
    nlinarith only [ab,mul_nonneg (mul_nonneg b0.le bp.le) (sub_nonneg.mpr ar.le)]
  · linarith only [c,lab,h,mul_comm B ((a.lcm b:ℕ):ℝ)]

theorem lcmRankinMass (S : Finset ℕ) (hS : divClosed S) (w : ℕ → ℝ) (R B t : ℝ)
    (r : 0 < R) (bp : 0 < B) (tp : 0 ≤ t) (size : ∀ a ∈ S, (a:ℝ) < R)
    (T : Finset ℕ) (box : ∀ m ∈ T, R^2/B < (m:ℝ)) :
    (∑ m ∈ T, (lcmCoeff S w m)^2) ≤ B^t *
      (∑ a ∈ S.filter (fun a : ℕ => R/B < (a:ℝ)), lcmColors a (fun p => (p:ℝ)^(-t))*(w a)^2)^2 := by
  classical
  let v := fun p : ℕ => (p:ℝ)^(-t)
  let V := fun a => lcmColors a v*(w a)^2
  let A := S.filter (fun a : ℕ => R/B < (a:ℝ))
  have vp (p : ℕ) : 0 ≤ v p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have v0 (a : ℕ) : 0 ≤ V a := mul_nonneg (prod_nonneg (fun p _ => by linarith [vp p])) (sq_nonneg _)
  have geo (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hm : a.lcm b ∈ T) :=
    rankinBoxGeometry R B a b (hS.2.1 _ ha).1 (hS.2.1 _ hb).1 r bp
      (size _ ha) (size _ hb) (box _ hm)
  have card (m : ℕ) (hm : m ∈ T) : ((lcmFiber S m).card:ℝ) ≤ B^t*lcmColors m v := by
    apply rankinFiberCard S hS m v _ (fun p _ => vp p) (Real.rpow_nonneg bp.le _)
    rintro ⟨a,b⟩ hz
    obtain ⟨ab,he⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    change a.lcm b = m at he
    subst m
    rw [gcdPower a b (hS.2.1 _ ha).2 (hS.2.1 _ hb).2,Real.rpow_neg (by positivity),← div_eq_mul_inv]
    apply (one_le_div (Real.rpow_pos_of_pos (by exact_mod_cast Nat.gcd_pos_of_pos_left b (hS.2.1 _ ha).1) _)).mpr
    exact Real.rpow_le_rpow (by positivity) (geo _ _ ha hb hm).2.2.le tp
  have per (m : ℕ) (hm : m ∈ T) : (lcmCoeff S w m)^2 ≤
      B^t*∑ z ∈ lcmFiber S m, V z.1*V z.2 := by
    rw [lcmCoeff_eq_sum_fiber]
    apply sq_sum_le_card_mul_sum_sq.trans
    apply (mul_le_mul_of_nonneg_right (card m hm) (sum_nonneg (fun _ _ => sq_nonneg _))).trans
    rw [mul_assoc,mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg bp.le _)
    apply sum_le_sum
    rintro ⟨a,b⟩ hz
    obtain ⟨ab,he⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    change a.lcm b = m at he
    subst m
    apply (mul_le_mul_of_nonneg_right (colorsSubmul a b (hS.2.1 _ ha).2 (hS.2.1 _ hb).2 v vp)
      (sq_nonneg (w a*w b))).trans_eq
    dsimp only [V]; ring
  have inc : (S ×ˢ S).filter (fun z : ℕ × ℕ => z.1.lcm z.2 ∈ T) ⊆ A ×ˢ A := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ab,hm⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,(geo a b ha hb hm).1⟩,
        mem_filter.mpr ⟨hb,(geo a b ha hb hm).2.1⟩⟩
  apply (sum_le_sum per).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg bp.le _)
  unfold lcmFiber
  rw [sum_fiberwise_eq_sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg inc (fun z _ _ => mul_nonneg (v0 z.1) (v0 z.2))).trans_eq
  rw [sum_product,pow_two,sum_mul]
  exact sum_congr rfl (fun a _ => (mul_sum A V (V a)).symm)

#print axioms lcmRankinMass
end
end LegendreP2.Proofs.H28
