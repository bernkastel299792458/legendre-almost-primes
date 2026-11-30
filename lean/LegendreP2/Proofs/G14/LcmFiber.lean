import LegendreP2.Skeleton.SieveSquare

/-! S5, AUDIT_LCM_S5, “矩的对象”.  Each prime of a squarefree lcm belongs
to the first factor, the second, or both.  We keep the two factors ordered. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G14

def lcmFiber (S : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun z => z.1.lcm z.2 = m

lemma lcmCoeff_eq_sum_fiber (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :
    lcmCoeff S w m = ∑ z ∈ lcmFiber S m, w z.1 * w z.2 := by
  simp [lcmCoeff, lcmFiber, sum_filter, sum_product]

lemma lcmSupport_squarefree {S : Finset ℕ} (hS : divClosed S) {m : ℕ}
    (hm : m ∈ lcmSupport S) : Squarefree m := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hm
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  have ha := (hS.2.1 i hi).2
  have hb := (hS.2.1 j hj).2
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero]
  exact max_le (ha.natFactorization_le_one p) (hb.natFactorization_le_one p)

private def primeLabel (i j p : ℕ) : Fin 3 :=
  if p ∣ i then (if p ∣ j then 2 else 0) else 1

private lemma primeLabel_left {i j p : ℕ} :
    primeLabel i j p ≠ 1 ↔ p ∣ i := by
  by_cases h : p ∣ i <;> by_cases h' : p ∣ j <;> simp [primeLabel, h, h']

private lemma primeLabel_right {i j p : ℕ} (hp : p ∣ i ∨ p ∣ j) :
    primeLabel i j p ≠ 0 ↔ p ∣ j := by
  rcases hp with hi | hj
  · by_cases h : p ∣ j <;> simp [primeLabel, hi, h]
  · by_cases h : p ∣ i <;> simp [primeLabel, hj, h]

lemma card_lcmFiber_le (S : Finset ℕ) (hS : divClosed S) (m : ℕ) :
    (lcmFiber S m).card ≤ 3 ^ m.primeFactors.card := by
  classical
  let encode (z : ↥(lcmFiber S m)) (p : ↥m.primeFactors) : Fin 3 :=
    primeLabel z.val.1 z.val.2 p.val
  have hinj : Function.Injective encode := by
    rintro ⟨⟨i,j⟩, hx⟩ ⟨⟨k,l⟩, hy⟩ he
    obtain ⟨hij, hx⟩ := mem_filter.mp hx
    obtain ⟨hkl, hy⟩ := mem_filter.mp hy
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    obtain ⟨hk, hl⟩ := mem_product.mp hkl
    change i.lcm j = m at hx
    change k.lcm l = m at hy
    have hm : m ≠ 0 := hx ▸ Nat.lcm_ne_zero (hS.2.1 _ hi).2.ne_zero (hS.2.1 _ hj).2.ne_zero
    have hleft (p : ℕ) (hp : p.Prime) : p ∣ m ↔ p ∣ i ∨ p ∣ j := hx ▸ hp.dvd_lcm
    have hright (p : ℕ) (hp : p.Prime) : p ∣ m ↔ p ∣ k ∨ p ∣ l := hy ▸ hp.dvd_lcm
    have label_eq (p : ℕ) (hp : p.Prime) (hd : p ∣ m) :
        primeLabel i j p = primeLabel k l p :=
      congrFun he (⟨p, hp.mem_primeFactors hd hm⟩ : ↥m.primeFactors)
    apply Subtype.ext
    apply Prod.ext
    · change i = k
      apply (Nat.Squarefree.ext_iff (hS.2.1 _ hi).2 (hS.2.1 _ hk).2).2
      intro p hp
      by_cases h : p ∣ m
      · rw [← @primeLabel_left i j p, ← @primeLabel_left k l p, label_eq p hp h]
      · exact iff_of_false (fun d => h ((hleft p hp).2 (.inl d)))
          (fun d => h ((hright p hp).2 (.inl d)))
    · change j = l
      apply (Nat.Squarefree.ext_iff (hS.2.1 _ hj).2 (hS.2.1 _ hl).2).2
      intro p hp
      by_cases h : p ∣ m
      · rw [← primeLabel_right ((hleft p hp).1 h),
            ← primeLabel_right ((hright p hp).1 h), label_eq p hp h]
      · exact iff_of_false (fun d => h ((hleft p hp).2 (.inr d)))
          (fun d => h ((hright p hp).2 (.inr d)))
  simpa using Fintype.card_le_of_injective encode hinj

end LegendreP2.Proofs.G14
