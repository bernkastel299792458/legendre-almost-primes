import LegendreP2.Proofs.H28.ACProduct

/-! S7 JOINT_PROOF §IV. A merged integer carries exactly one weight:
every outer prime lies above the smoothness cutoff of the inner factor. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton G28 Finset
noncomputable section

theorem smoothProductInj (Q U : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (away : ∀ q ∈ Q, ∀ u ∈ U, ¬q ∣ u) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)) := by
  rintro ⟨q,u⟩ hu ⟨p,v⟩ hv h
  obtain ⟨hq,hu⟩ := mem_product.mp hu
  obtain ⟨hp',hv⟩ := mem_product.mp hv
  change q*u = p*v at h
  have dvd : q ∣ p*v := h ▸ Nat.dvd_mul_right q u
  have eq := ((hp q hq).dvd_mul.mp dvd).resolve_right (away q hq v hv)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (hp q hq) (hp p hp')).mp eq
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hp q hq).pos h)

theorem geProductInj (Q : Finset ℕ) (C R : ℝ) (M g e : ℕ)
    (primes : ∀ q ∈ Q, q.Prime ∧ C ≤ (q:ℝ)) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2)
      (Q ×ˢ geAxis (gramSupport R C) M g e : Finset (ℕ × ℕ)) := by
  apply smoothProductInj _ _ (fun q hq => (primes q hq).1)
  intro q hq u hu dvd
  obtain ⟨_,d⟩ := mem_filter.mp hu
  have support := (mem_filter.mp d).2
  have contains := (primes q hq).1.mem_primeFactors
    (dvd_mul_of_dvd_right dvd (g*e)) (Nat.ne_of_gt support.1)
  exact (not_lt_of_ge (primes q hq).2) (support.2.2 q contains)

theorem productAt (Q U : Finset ℕ) (a b : ℕ → ℝ)
    (inj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)))
    (q u : ℕ) (hq : q ∈ Q) (hu : u ∈ U) :
    productWeight Q U a b (q*u) = a q*b u := by
  unfold productWeight
  have inSet : (q,u) ∈ Q ×ˢ U := mem_product.mpr ⟨hq,hu⟩
  have member : (q,u) ∈ (Q ×ˢ U).filter (fun t => t.1*t.2 = q*u) :=
    mem_filter.mpr ⟨inSet,rfl⟩
  apply sum_eq_single_of_mem (q,u) member
  intro t ht ne
  obtain ⟨ht,e⟩ := mem_filter.mp ht
  exact (ne (inj ht inSet e)).elim

theorem productEnergy (Q U : Finset ℕ) (a b : ℕ → ℝ)
    (inj : Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) (Q ×ˢ U : Finset (ℕ × ℕ)))
    (box : ℕ → Prop) [DecidablePred box] :
    (∑ m ∈ (productAxis Q U).filter box, (productWeight Q U a b m)^2) =
      ∑ q ∈ Q, a q^2 * ∑ u ∈ U.filter (fun u => box (q*u)), b u^2 := by
  rw [sum_filter,productAxis,sum_image inj,sum_product]
  apply sum_congr rfl
  intro q hq
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro u hu
  simp only [productAt Q U a b inj q u hq hu,mul_pow,mul_ite,mul_zero]

#print axioms geProductInj
#print axioms productEnergy
end
end LegendreP2.Proofs.H28
