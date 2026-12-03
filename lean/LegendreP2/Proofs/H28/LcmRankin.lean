import LegendreP2.Proofs.G14.LcmBox

/-! S7 JOINT_PROOF §V. Count an ordered representation of an lcm
by marking its common primes before applying Cauchy on the same fiber. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G14 Finset
noncomputable section
private def rankLabel (i j p : ℕ) : Fin 3 :=
  if p ∣ i then (if p ∣ j then 2 else 0) else 1

private lemma rankLabel_left {i j p : ℕ} :
    rankLabel i j p ≠ 1 ↔ p ∣ i := by
  by_cases h : p ∣ i <;> by_cases h' : p ∣ j <;> simp [rankLabel, h, h']

private lemma rankLabel_right {i j p : ℕ} (hp : p ∣ i ∨ p ∣ j) :
    rankLabel i j p ≠ 0 ↔ p ∣ j := by
  rcases hp with hi | hj
  · by_cases h : p ∣ j <;> simp [rankLabel, hi, h]
  · by_cases h : p ∣ i <;> simp [rankLabel, hj, h]

private def labels (S : Finset ℕ) (m : ℕ) (z : ↥(lcmFiber S m)) (p : ↥m.primeFactors) : Fin 3 :=
  rankLabel z.val.1 z.val.2 p.val

private theorem labelInjective (S : Finset ℕ) (hS : divClosed S) (m : ℕ) :
    Function.Injective (labels S m) := by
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
      rankLabel i j p = rankLabel k l p :=
    congrFun he (⟨p, hp.mem_primeFactors hd hm⟩ : ↥m.primeFactors)
  apply Subtype.ext
  apply Prod.ext
  · change i = k
    apply (Nat.Squarefree.ext_iff (hS.2.1 _ hi).2 (hS.2.1 _ hk).2).2
    intro p hp
    by_cases h : p ∣ m
    · rw [← @rankLabel_left i j p, ← @rankLabel_left k l p, label_eq p hp h]
    · exact iff_of_false (fun d => h ((hleft p hp).2 (.inl d)))
        (fun d => h ((hright p hp).2 (.inl d)))
  · change j = l
    apply (Nat.Squarefree.ext_iff (hS.2.1 _ hj).2 (hS.2.1 _ hl).2).2
    intro p hp
    by_cases h : p ∣ m
    · rw [← rankLabel_right ((hleft p hp).1 h),
          ← rankLabel_right ((hright p hp).1 h), label_eq p hp h]
    · exact iff_of_false (fun d => h ((hleft p hp).2 (.inr d)))
        (fun d => h ((hright p hp).2 (.inr d)))

def fiberProduct (m : ℕ) (v : ℕ → ℝ) (z : ℕ × ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, if p ∣ z.1 ∧ p ∣ z.2 then v p else 1

def lcmColors (m : ℕ) (v : ℕ → ℝ) : ℝ := ∏ p ∈ m.primeFactors, (2+v p)

theorem weightedFiber (S : Finset ℕ) (hS : divClosed S) (m : ℕ) (v : ℕ → ℝ)
    (vp : ∀ p ∈ m.primeFactors, 0 ≤ v p) :
    ∑ z ∈ lcmFiber S m, fiberProduct m v z ≤ lcmColors m v := by
  classical
  let F := lcmFiber S m
  let cost (p : ↥m.primeFactors) (c : Fin 3) := if c=2 then v p else 1
  let value (f : ↥m.primeFactors → Fin 3) := ∏ p, cost p (f p)
  have repr (z : ↥F) : value (labels S m z) = fiberProduct m v z := by
    unfold value fiberProduct
    rw [← prod_coe_sort m.primeFactors (fun p => if p ∣ z.val.1 ∧ p ∣ z.val.2 then v p else 1)]
    apply prod_congr rfl
    intro p _
    by_cases a : (p.val:ℕ) ∣ z.val.1 <;> by_cases b : (p.val:ℕ) ∣ z.val.2 <;>
      simp [cost,labels,rankLabel,a,b]
  have cost0 (f : ↥m.primeFactors → Fin 3) : 0 ≤ value f := by
    apply prod_nonneg
    intro p _
    dsimp only [cost]
    split <;> first | exact vp p p.property | positivity
  calc
    _ = ∑ z : ↥F, value (labels S m z) := by simp only [repr,sum_coe_sort,F]
    _ = ∑ f ∈ (univ : Finset (↥F)).image (labels S m), value f := by
      rw [sum_image (labelInjective S hS m).injOn]
    _ ≤ ∑ f, value f := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => cost0 f)
    _ = lcmColors m v := by
      dsimp only [value,lcmColors]
      rw [← Fintype.prod_sum,← prod_coe_sort m.primeFactors (fun p => 2+v p)]
      apply prod_congr rfl
      intro p _
      simp [Fin.sum_univ_three,cost]; ring

theorem rankinFiberCard (S : Finset ℕ) (hS : divClosed S) (m : ℕ) (v : ℕ → ℝ) (B : ℝ)
    (vp : ∀ p ∈ m.primeFactors, 0 ≤ v p) (b0 : 0 ≤ B)
    (budget : ∀ z ∈ lcmFiber S m, 1 ≤ B*fiberProduct m v z) :
    ((lcmFiber S m).card:ℝ) ≤ B*lcmColors m v := by
  calc
    _ = ∑ _z ∈ lcmFiber S m, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum budget
    _ = B*(∑ z ∈ lcmFiber S m, fiberProduct m v z) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (weightedFiber S hS m v vp) b0

#print axioms weightedFiber
#print axioms rankinFiberCard
end
end LegendreP2.Proofs.H28
