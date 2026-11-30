module

public import LegendreP2.Rosser.Divisors

/-!
# The strict level of the tagged Rosser support

Manuscript v2, Lemma 4.1, last paragraph, and R1, audit_hybrid §3.
The empty divisor and the unchecked singleton of the lower sieve determine
exactly when all supported divisors are strictly smaller than the level.
-/

public section

namespace LegendreP2.Rosser

private theorem empty_or_insert_min (s : Finset ℕ) :
    s = ∅ ∨ ∃ p u, s = insert p u ∧ ∀ r ∈ u, p < r := by
  induction s using Finset.induction_on_min with
  | empty => exact Or.inl rfl
  | insert p u h _ => exact Or.inr ⟨p, u, rfl, h⟩

private theorem above_insert_min_eq (p : ℕ) (u : Finset ℕ)
    (h : ∀ r ∈ u, p < r) : above (insert p u) p = u := by
  ext r
  simp only [above, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hr, hpr⟩
    · exact (lt_irrefl _ hpr).elim
    · exact hr
  · exact fun hr ↦ ⟨Or.inr hr, h r hr⟩

private theorem last_two (upper : Bool) (t : ℕ → ℝ) (L : ℝ)
    (p q : ℕ) (u : Finset ℕ) (hpq : p < q) (hmin : ∀ r ∈ u, q < r)
    (hpos : 1 ≤ (p : ℝ))
    (htag : ∀ r ∈ insert p (insert q u), Real.log r ≤ t r)
    (h : supported upper t L (insert p (insert q u))) :
    ∑ r ∈ insert p (insert q u), Real.log (r : ℝ) < L := by
  have hpmin : ∀ r ∈ insert q u, p < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hpq
    · exact hpq.trans (hmin r hr)
  have hp : p ∉ insert q u := fun hm ↦ (hpmin p hm).false
  have hq : q ∉ u := fun hm ↦ (hmin q hm).false
  have h₁ := above_insert_min_eq p (insert q u) hpmin
  have h₂ : above (insert p (insert q u)) q = u := by
    rw [← above_insert_min_eq q u hmin]
    ext r
    simp only [above, Finset.mem_filter, Finset.mem_insert]
    grind
  have hlogp := Real.log_nonneg hpos
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hlogpq := Real.log_le_log hp₀ (show (p : ℝ) ≤ q by exact_mod_cast hpq.le)
  have hp' := htag p (Finset.mem_insert_self ..)
  have hq' := htag q (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have hsum : (∑ r ∈ u, Real.log (r : ℝ)) ≤ ∑ r ∈ u, t r :=
    Finset.sum_le_sum fun r hr ↦ htag r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
  rw [Finset.sum_insert hp, Finset.sum_insert hq]
  by_cases hc : checked upper (u.card + 2)
  · have hx := h p (Finset.mem_insert_self ..)
    rw [h₁, Finset.card_insert_of_notMem hq, Finset.sum_insert hq] at hx
    linarith [hx hc]
  · have hc' : checked upper (u.card + 1) := by
      cases upper <;> simp [checked] at hc ⊢ <;> omega
    have hx := h q (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    rw [h₂] at hx
    linarith [hx hc']

private theorem prod_lt_of_log_sum_lt {s : Finset ℕ} {D : ℝ}
    (hD : 0 < D) (hp : ∀ p ∈ s, Nat.Prime p)
    (h : ∑ p ∈ s, Real.log (p : ℝ) < Real.log D) :
    ((∏ p ∈ s, p : ℕ) : ℝ) < D := by
  have hpos : ∀ p ∈ s, 0 < (p : ℝ) := fun p h ↦ by exact_mod_cast (hp p h).pos
  rw [Nat.cast_prod]
  apply (Real.log_lt_log_iff (Finset.prod_pos hpos) hD).mp
  rwa [Real.log_prod (fun p hp ↦ (hpos p hp).ne')]

/-- Necessary and sufficient conditions for the strict support bound over all
squarefree divisors of the sieve product. -/
theorem support_level_iff (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hD : 0 < D) :
    (∀ s ⊆ P, supported upper t (Real.log D) s → ((∏ p ∈ s, p : ℕ) : ℝ) < D) ↔
      1 < D ∧ (upper = false → ∀ p ∈ P, (p : ℝ) < D) := by
  constructor
  · intro h
    constructor
    · simpa using h ∅ (Finset.empty_subset _) (by simp [supported])
    · rintro rfl p hp
      have hsing : supported false t (Real.log D) {p} := by
        have ha : above {p} p = ∅ := by
          simpa using above_insert_min_eq p ∅ (by simp)
        simp [supported, checked, ha]
      simpa using h {p} (Finset.singleton_subset_iff.mpr hp) hsing
  · rintro ⟨hdelta, hsingle⟩ s hs h
    rcases empty_or_insert_min s with rfl | ⟨p, v, rfl, hpmin⟩
    · simpa using hdelta
    rcases empty_or_insert_min v with rfl | ⟨q, u, rfl, hmin⟩
    · have hp := hs (Finset.mem_insert_self p ∅)
      cases upper with
      | false => simpa using hsingle rfl p hp
      | true =>
        have ht := h p (Finset.mem_insert_self ..)
        rw [above_insert_min_eq p ∅ (by simp)] at ht
        simp [checked] at ht
        have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (hprime p hp).pos
        have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).one_le
        have hlt : Real.log (p : ℝ) < Real.log D := by
          linarith [Real.log_nonneg hp₁, htag p hp]
        simpa using (Real.log_lt_log_iff hp₀ hD).mp hlt
    · have hp := hprime p (hs (Finset.mem_insert_self ..))
      apply prod_lt_of_log_sum_lt hD (fun r hr ↦ hprime r (hs hr))
      exact last_two upper t (Real.log D) p q u (hpmin q (Finset.mem_insert_self ..))
        hmin (by exact_mod_cast hp.one_le) (fun r hr ↦ htag r (hs hr)) h

/-- The usual sufficient levels at the largest actual sieve prime, including equality. -/
theorem support_level_of_max (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hP : P.Nonempty)
    (hmax : (if upper then (P.max' hP : ℝ) else (P.max' hP : ℝ) ^ 2) ≤ D)
    {s : Finset ℕ} (hs : s ⊆ P) (h : supported upper t (Real.log D) s) :
    ((∏ p ∈ s, p : ℕ) : ℝ) < D := by
  have hlarge : 1 < (P.max' hP : ℝ) := by
    exact_mod_cast (hprime _ (P.max'_mem hP)).one_lt
  have hsquare : (P.max' hP : ℝ) < (P.max' hP : ℝ) ^ 2 := by nlinarith
  have hdelta : 1 < D := by
    cases upper
    · exact (hlarge.trans hsquare).trans_le hmax
    · exact hlarge.trans_le hmax
  apply (support_level_iff upper P t D hprime htag (by linarith)).2 ⟨hdelta, ?_⟩ s hs h
  rintro rfl p hp
  have hle : (p : ℝ) ≤ (P.max' hP : ℝ) := by exact_mod_cast P.le_max' p hp
  exact hle.trans_lt (hsquare.trans_le (by simpa using hmax))

/-- Every integer carrying a nonzero Rosser weight lies strictly below the
usual upper or lower sieve level. -/
theorem rosserWeight_ne_zero_lt_of_max (upper : Bool) (P : Finset ℕ) (t : ℕ → ℝ) (D : ℝ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (htag : ∀ p ∈ P, Real.log p ≤ t p) (hP : P.Nonempty)
    (hmax : (if upper then (P.max' hP : ℝ) else (P.max' hP : ℝ) ^ 2) ≤ D)
    (d : ℕ) (hd : rosserWeight P upper t (Real.log D) d ≠ 0) : (d : ℝ) < D := by
  classical
  unfold rosserWeight at hd
  split_ifs at hd with ht
  · have hμ : ArithmeticFunction.moebius d ≠ 0 := by exact_mod_cast hd
    have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
    have h := support_level_of_max upper P t D hprime htag hP hmax ht.1 ht.2
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at h
  · exact (hd rfl).elim

end LegendreP2.Rosser
