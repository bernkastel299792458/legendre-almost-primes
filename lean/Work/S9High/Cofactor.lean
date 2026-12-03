import S9High.HarmonicChain
import LegendreP2.Proofs.G28.SquarePrice

namespace LegendreP2.Proofs.RestrictedCofactor
open LegendreP2.Skeleton Finset
open private full_mem support_sub_full from LegendreP2.Proofs.G28.SquarePrice
noncomputable section
set_option maxHeartbeats 0

/-- A prime removed from a squarefree divisor preserves the primary prime cutoff. -/
theorem primeCoeff_restricted (R C : ℝ) (p : ℕ) (hp : p.Prime) (hR : 1 < R) :
    |selbergCoeff (gramSupport R C) p| * gram (gramSupport R C) ≤
      (p : ℝ)/((p : ℝ)-1) * gram (gramSupport (R/p) C) := by
  classical
  let S := gramSupport R C
  let T := S.filter (p ∣ ·)
  let small := gramSupport (R/p) C
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hG : 0 < gram S := by
    apply sum_pos' (fun _ _ => by positivity)
    refine ⟨1, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (by simpa using hR)),
      by decide, squarefree_one, ?_⟩, by simp⟩
    intro u hu
    rw [Nat.primeFactors_one] at hu
    exact (notMem_empty u hu).elim
  have prop {d : ℕ} (hd : d ∈ T) : d / p ∈ small ∧
      ((d.totient : ℝ) : ℝ) = ((p : ℝ)-1) * (d / p).totient := by
    obtain ⟨hm, hpd⟩ := mem_filter.mp hd
    obtain ⟨hlt, hpos, hsf⟩ := full_mem.mp (support_sub_full R C hm)
    have he := Nat.mul_div_cancel' hpd
    have hcop := Nat.coprime_of_squarefree_mul (he.symm ▸ hsf)
    have hc : (p : ℝ) * (d/p : ℕ) = d := by exact_mod_cast he
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ((lt_div_iff₀ hpp).mpr (by rwa [mul_comm,hc]))),
      Nat.div_pos (Nat.le_of_dvd hpos hpd) hp.pos,
      hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd), fun u hu =>
        (mem_filter.mp hm).2.2.2 u (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpd) hpos.ne' hu)⟩, ?_⟩
    conv_lhs => rw [← he, Nat.totient_mul hcop, Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    rfl
  have hsum : (∑ d ∈ T, (d.totient : ℝ)⁻¹) ≤
      (∑ k ∈ small, (k.totient : ℝ)⁻¹) / ((p : ℝ)-1) := by
    calc
      _ = (∑ d ∈ T, ((d/p).totient : ℝ)⁻¹) / ((p : ℝ)-1) := by
        rw [sum_div]; apply sum_congr rfl; intro d hd
        rw [(prop hd).2, mul_inv_rev, div_eq_mul_inv]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        apply sum_le_sum_of_injOn (fun d => d/p)
        · intro i hi j hj heq
          exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
            ((congrArg (p*·) heq).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
        · exact image_subset_iff.mpr fun _ hd => (prop hd).1
        · intro _ _; exact le_rfl
        · intros; positivity
  have hμ {d : ℕ} (hs : Squarefree d) : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one]
  change |selbergCoeff S p| * gram S ≤ _
  rw [selbergCoeff, abs_mul, abs_of_pos hpp, mul_assoc]
  calc
    _ ≤ (p : ℝ) * ((∑ d ∈ T, |(ArithmeticFunction.moebius (d/p) : ℝ) *
        ArithmeticFunction.moebius d / (gram S * d.totient)|) * gram S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hG.le) hpp.le
    _ = (p : ℝ) * ∑ d ∈ T, (d.totient : ℝ)⁻¹ := by
      rw [sum_mul]; congr 1; apply sum_congr rfl; intro d hd
      obtain ⟨hm, hpd⟩ := mem_filter.mp hd
      obtain ⟨_, hdpos, hs⟩ := full_mem.mp (support_sub_full R C hm)
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
      rw [abs_div, abs_mul, hμ hs, hμ (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)),
        abs_of_pos (mul_pos hG hφ), one_mul]
      field_simp
    _ ≤ _ := by simpa [gram, small, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm]
        using mul_le_mul_of_nonneg_left hsum hpp.le


/-- A finite rectangle of excluded products gives a certified upper bound on the
    restricted cofactor Gram sum. Each product has exactly one prime at least C. -/
private theorem pack (U C D : ℝ) (P B : Finset ℕ)
    (fits : ∀ t ∈ P, t.Prime ∧ C ≤ (t:ℝ) ∧ D*t ≤ U) (small : D ≤ C)
    (sub : gramSupport U C ⊆ B)
    (inside : ∀ t ∈ P, ∀ a ∈ gramSupport D D, t*a ∈ B) :
    gram (gramSupport U C) + gram (gramSupport D D)*(∑ t ∈ P, (t:ℝ)⁻¹) ≤
      gram B := by
  classical
  let A := gramSupport D D
  let missing := B \ gramSupport U C
  let f := fun v : ℕ × ℕ => v.1 * v.2
  have split (t a : ℕ) (ht : t ∈ P) (ha : a ∈ A) :
      t.Coprime a ∧ 0 < a ∧ Squarefree a ∧ (a:ℝ)<C := by
    obtain ⟨pr,ct,_⟩ := fits t ht
    obtain ⟨size,pos,sq⟩ := full_mem.mp ha
    have at' : a<t := Nat.cast_lt.mp ((size.trans_le small).trans_le ct)
    exact ⟨pr.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt at') (Nat.le_of_dvd pos h)),pos,sq,size.trans_le small⟩
  have included (v : ℕ × ℕ) (hv : v ∈ P ×ˢ A) : f v ∈ missing := by
    obtain ⟨ht,ha⟩ := mem_product.mp hv
    obtain ⟨pr,ct,fit⟩ := fits v.1 ht
    obtain ⟨cop,pos,sq,ac⟩ := split v.1 v.2 ht ha
    have posf : 0 < f v := Nat.mul_pos pr.pos pos
    apply mem_sdiff.mpr
    refine ⟨inside v.1 ht v.2 ha,?_⟩
    intro bad
    have factor : v.1 ∈ (f v).primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_right _ _,posf.ne'⟩
    exact (not_lt_of_ge ct) ((mem_filter.mp bad).2.2.2 _ factor)
  have inj : Set.InjOn f ↑(P ×ˢ A) := by
    intro v hv u hu eq
    obtain ⟨pv,av⟩ := mem_product.mp hv
    obtain ⟨pu,au⟩ := mem_product.mp hu
    obtain ⟨pr,cut,_⟩ := fits v.1 pv
    obtain ⟨pr',_,_⟩ := fits u.1 pu
    have pos := (split u.1 u.2 pu au).2.1
    have lt' : u.2<v.1 := Nat.cast_lt.mp ((split u.1 u.2 pu au).2.2.2.trans_le cut)
    have dvd : v.1 ∣ f u := by rw [←eq]; exact dvd_mul_right v.1 v.2
    have first : v.1 = u.1 := (Nat.prime_dvd_prime_iff_eq pr pr').mp
      ((pr.dvd_mul.mp dvd).resolve_right (fun h => (Nat.not_le_of_lt lt') (Nat.le_of_dvd pos h)))
    have same : v.1*v.2=v.1*u.2 := by simpa only [f,←first] using eq
    exact Prod.ext first (Nat.eq_of_mul_eq_mul_left pr.pos same)
  have lower : (∑ v ∈ P ×ˢ A, (v.1:ℝ)⁻¹*(v.2.totient:ℝ)⁻¹) ≤ gram missing := by
    apply sum_le_sum_of_injOn f inj (image_subset_iff.mpr included)
    · intro v hv
      obtain ⟨ht,ha⟩ := mem_product.mp hv
      obtain ⟨pr,_,_⟩ := fits v.1 ht
      obtain ⟨cop,pos,_,_⟩ := split v.1 v.2 ht ha
      dsimp [f]
      rw [Nat.totient_mul cop,Nat.cast_mul,mul_inv_rev,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←one_div, ←one_div]
      apply one_div_le_one_div_of_le
      · exact Nat.cast_pos.mpr (Nat.totient_pos.mpr pr.pos)
      · exact Nat.cast_le.mpr (Nat.totient_le _)
    · intros; positivity
  rw [Finset.sum_product] at lower
  simp_rw [←Finset.mul_sum] at lower
  rw [←Finset.sum_mul] at lower
  have eq : gram missing + gram (gramSupport U C) = gram B := sum_sdiff sub
  change gram (gramSupport U C) + gram A * _ ≤ _
  rw [←eq, add_comm (gram missing), mul_comm (gram A)]
  exact add_le_add le_rfl lower

private theorem product_full (U C D : ℝ) {t a : ℕ} (pr : t.Prime) (ct : C ≤ (t:ℝ))
    (fit : D*t ≤ U) (small : D ≤ C) (ha : a ∈ gramSupport D D) : t*a ∈ gramSupport U U := by
  obtain ⟨size,pos,sq⟩ := full_mem.mp ha
  have less : a<t := Nat.cast_lt.mp ((size.trans_le small).trans_le ct)
  have cop := pr.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt less) (Nat.le_of_dvd pos h))
  apply full_mem.mpr
  refine ⟨?_,Nat.mul_pos pr.pos pos,(Nat.squarefree_mul cop).mpr ⟨pr.squarefree,sq⟩⟩
  rw [Nat.cast_mul,mul_comm]
  exact (mul_lt_mul_of_pos_right size (Nat.cast_pos.mpr pr.pos)).trans_le fit

theorem rectangle (U C D : ℝ) (P : Finset ℕ)
    (fits : ∀ t ∈ P, t.Prime ∧ C ≤ (t:ℝ) ∧ D*t ≤ U) (small : D ≤ C) :
    gram (gramSupport U C) + gram (gramSupport D D)*(∑ t ∈ P, (t:ℝ)⁻¹) ≤
      gram (gramSupport U U) :=
  pack U C D P _ fits small (support_sub_full U C)
    (fun t ht a ha => product_full _ _ _ (fits t ht).1 (fits t ht).2.1 (fits t ht).2.2 small ha)

/-- Adjacent prime-cutoff rectangles telescope without charging a product twice. -/
theorem rectangle_gap (U C V D : ℝ) (P : Finset ℕ)
    (fits : ∀ t ∈ P, t.Prime ∧ C ≤ (t:ℝ) ∧ D*t ≤ U) (small : D ≤ C) (cv : C ≤ V)
    (cap : ∀ t ∈ P, (t:ℝ)<V) :
    gram (gramSupport U C) + gram (gramSupport D D)*(∑ t ∈ P, (t:ℝ)⁻¹) ≤
      gram (gramSupport U V) := by
  apply pack U C D P _ fits small
  · intro d hd
    obtain ⟨bound,pos,sq,factors⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨bound,pos,sq,fun u hu => (factors u hu).trans_le cv⟩
  · intro t ht a ha
    obtain ⟨pr,ct,fit⟩ := fits t ht
    obtain ⟨size,pos,sq,_⟩ := mem_filter.mp (product_full _ _ _ pr ct fit small ha)
    refine mem_filter.mpr ⟨size,pos,sq,?_⟩
    intro u hu
    obtain ⟨pu,dvd,_⟩ := Nat.mem_primeFactors.mp hu
    rcases pu.dvd_mul.mp dvd with left | right
    · have eq := (Nat.prime_dvd_prime_iff_eq pu pr).mp left
      simpa only [eq] using cap t ht
    · obtain ⟨asize,apos,_⟩ := full_mem.mp ha
      exact ((Nat.cast_le.mpr (Nat.le_of_dvd apos right)).trans_lt asize).trans_le (small.trans cv)

#print axioms rectangle_gap

#print axioms primeCoeff_restricted
#print axioms rectangle
end
end LegendreP2.Proofs.RestrictedCofactor
