import LegendreP2.Skeleton.SieveSquare

/-! G2b. The forbidden-prime subtraction for the Selberg Gram sum, as in
S8 SMOOTH_PROOF, section 分母, and S9 PROOF §5. The subtraction is exact
when the strict support radius is at most the square of the prime cutoff. -/
noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.G13

private abbrev forbidden (R C : ℝ) :=
  (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ))

private abbrev excluded (R C : ℝ) := gramSupport R R \ gramSupport R C

private abbrev pairs (R C : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (forbidden R C).sigma (fun p => gramSupport (R/p) (R/p))

private abbrev mass (d : ℕ) := (Nat.totient d : ℝ)⁻¹

private abbrev pairMass (x : Σ _ : ℕ, ℕ) := mass x.2 / (x.1-1 : ℝ)

private theorem mem_full {R : ℝ} {d : ℕ} :
    d ∈ gramSupport R R ↔ (d : ℝ) < R ∧ 0 < d ∧ Squarefree d := by
  simp only [gramSupport, mem_filter, mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
    fun ⟨hlt, hpos, hsq⟩ => ⟨hlt, hpos, hsq, fun _ hp =>
      lt_of_le_of_lt (by exact_mod_cast Nat.le_of_mem_primeFactors hp) hlt⟩⟩

private theorem excluded_mass (R C : ℝ) :
    ∑ d ∈ excluded R C, mass d = gram (gramSupport R R) - gram (gramSupport R C) := by
  apply sum_sdiff_eq_sub
  intro d hd
  obtain ⟨hR, hpos, hsq, _⟩ := mem_filter.mp hd
  exact mem_full.mpr ⟨Nat.lt_ceil.mp (mem_range.mp hR), hpos, hsq⟩

private theorem pair_mass_sum (R C : ℝ) :
    ∑ x ∈ pairs R C, pairMass x =
      ∑ p ∈ forbidden R C, gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ) := by
  rw [Finset.sum_sigma]
  simp only [pairMass, gram, mass, sum_div]

private theorem mass_mul {p k : ℕ} (hp : p.Prime) (h : p.Coprime k) :
    mass (p*k) = pairMass ⟨p,k⟩ := by
  simp only [mass, pairMass, Nat.totient_mul h, Nat.totient_prime hp, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]

/-- Each excluded integer has at least one prime and cofactor representation
with the correct mass. Multiplication recovers the original integer. -/
private theorem has_pair {R C : ℝ} {d : ℕ} (hd : d ∈ excluded R C) :
    ∃ x ∈ pairs R C, x.1 * x.2 = d ∧ mass d = pairMass x := by
  obtain ⟨hf, hn⟩ := mem_sdiff.mp hd
  obtain ⟨hR, hpos, hsq⟩ := mem_full.mp hf
  have hex : ∃ p ∈ d.primeFactors, C ≤ (p : ℝ) := by
    by_contra! hh
    exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hR), hpos, hsq, hh⟩)
  obtain ⟨p, hp, hC⟩ := hex
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp
  subst d
  have hppos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hpos
  have hklt : (k : ℝ) < R/p := by
    apply (lt_div_iff₀ hppos).mpr
    simpa only [Nat.cast_mul, mul_comm] using hR
  have hsplit := Nat.squarefree_mul_iff.mp hsq
  refine ⟨⟨p, k⟩, mem_sigma.mpr ⟨?_, mem_full.mpr ⟨hklt, hkpos, hsplit.2.2⟩⟩,
    rfl, mass_mul hprime hsplit.1⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
    (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_mem_primeFactors hp) hR)), hprime, hC⟩

theorem restricted_gram (R C : ℝ) (hc : 1 < C) (hr : C ≤ R) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) ≤ gram (gramSupport R C) := by
  classical
  choose! f hmem hprod hmass using fun d (hd : d ∈ excluded R C) => has_pair hd
  have hbound : ∑ d ∈ excluded R C, mass d ≤ ∑ x ∈ pairs R C, pairMass x := by
    apply Finset.sum_le_sum_of_injOn f
    · intro a ha b hb heq
      exact (hprod a ha).symm.trans ((congrArg (fun x : Σ _ : ℕ, ℕ => x.1 * x.2)
        heq).trans (hprod b hb))
    · exact image_subset_iff.mpr hmem
    · exact fun d hd => (hmass d hd).le
    · intro x hx _
      have hprime := (mem_filter.mp (mem_sigma.mp hx).1).2.1
      have hp : (1 : ℝ) ≤ x.1 := by exact_mod_cast hprime.one_le
      exact div_nonneg (by positivity) (sub_nonneg.mpr hp)
  rw [excluded_mass, pair_mass_sum] at hbound
  linarith

private theorem restricted_exact_of_short (R C : ℝ)
    (hshort : ∀ p ∈ forbidden R C, R ≤ C * p) :
    gram (gramSupport R R) -
      (∑ p ∈ forbidden R C, gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) =
      gram (gramSupport R C) := by
  classical
  have small {p k : ℕ} (hpk : (⟨p,k⟩ : Σ _ : ℕ, ℕ) ∈ pairs R C) :
      (k : ℝ) < C := by
    obtain ⟨hpf, hk⟩ := mem_sigma.mp hpk
    have hp := (mem_filter.mp hpf).2.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact (mem_full.mp hk).1.trans_le ((div_le_iff₀ hp0).2 (hshort p hpf))
  have factors {p k : ℕ} (hpk : (⟨p,k⟩ : Σ _ : ℕ, ℕ) ∈ pairs R C) :
      p * k ∈ excluded R C ∧ mass (p*k) = pairMass ⟨p,k⟩ := by
    obtain ⟨hpf, hk⟩ := mem_sigma.mp hpk
    obtain ⟨hp, hC⟩ := (mem_filter.mp hpf).2
    obtain ⟨hkR, hk0, hksq⟩ := mem_full.mp hk
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hklt : k < p := by exact_mod_cast (small hpk).trans_le hC
    have hcp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hklt)
    have hs := Nat.squarefree_mul_iff.mpr ⟨hcp, hp.squarefree, hksq⟩
    have hmem : p ∈ (p*k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, (Nat.mul_pos hp.pos hk0).ne'⟩
    refine ⟨mem_sdiff.mpr ⟨mem_full.mpr ⟨?_, Nat.mul_pos hp.pos hk0, hs⟩, ?_⟩,
      mass_mul hp hcp⟩
    · simpa only [Nat.cast_mul, mul_comm] using (lt_div_iff₀ hp0).mp hkR
    · intro h
      exact (not_lt_of_ge hC) ((mem_filter.mp h).2.2.2 p hmem)
  have he : ∑ x ∈ pairs R C, pairMass x = ∑ d ∈ excluded R C, mass d := by
    apply sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 * x.2)
    · exact fun x hx => (factors hx).1
    · rintro ⟨p,k⟩ hx ⟨q,l⟩ hy heq
      obtain ⟨hp, hCp⟩ := (mem_filter.mp (mem_sigma.mp hx).1).2
      obtain ⟨hq, _⟩ := (mem_filter.mp (mem_sigma.mp hy).1).2
      have hl0 := (mem_full.mp (mem_sigma.mp hy).2).2.1
      change p*k = q*l at heq
      have hpdiv : p ∣ q*l := heq ▸ dvd_mul_right p k
      rcases hp.dvd_mul.mp hpdiv with hpq | hpl
      · have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
        subst q
        exact congrArg (Sigma.mk p) (Nat.eq_of_mul_eq_mul_left hp.pos heq)
      · have hlt : l < p := by exact_mod_cast (small hy).trans_le hCp
        exact False.elim ((Nat.not_dvd_of_pos_of_lt hl0 hlt) hpl)
    · intro d hd
      obtain ⟨x,hx,he,_⟩ := has_pair hd
      exact ⟨x,hx,he⟩
    · exact fun x hx => (factors hx).2.symm
  rw [pair_mass_sum, excluded_mass] at he
  linarith

/-- Below the square of the cutoff each excluded integer has a unique
forbidden prime, and every cofactor in the full subtraction is coprime to it. -/
theorem restricted_gram_exact (R C : ℝ) (hc : 1 < C) (hshort : R ≤ C^2) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        gram (gramSupport (R/p) (R/p)) / (p-1 : ℝ)) = gram (gramSupport R C) := by
  apply restricted_exact_of_short
  intro p hp
  rw [sq] at hshort
  exact hshort.trans (mul_le_mul_of_nonneg_left (mem_filter.mp hp).2.2 (by linarith))

/-- For R ≤ 2C the strict cofactor range consists only of 1 for every
forbidden prime in the sum. -/
theorem restricted_gram_twice (R C : ℝ) (hc : 1 < C) (hshort : R ≤ 2*C) :
    gram (gramSupport R R) -
      (∑ p ∈ (Finset.range ⌈R⌉₊).filter (fun p : ℕ => p.Prime ∧ C ≤ (p : ℝ)),
        1 / (p-1 : ℝ)) = gram (gramSupport R C) := by
  have he := restricted_exact_of_short R C (by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
    nlinarith [mul_nonneg (by linarith : 0 ≤ C) (sub_nonneg.mpr h2)])
  convert he using 2
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpR, hprime, hC⟩ := mem_filter.mp hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have h1 : 1 < R/p := (one_lt_div hpos).mpr (Nat.lt_ceil.mp (mem_range.mp hpR))
  have h2 : R/p ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hsup : gramSupport (R/p) (R/p) = {1} := by
    ext n
    rw [mem_full, mem_singleton]
    constructor
    · rintro ⟨h, hn, _⟩
      have : n < 2 := by exact_mod_cast h.trans_le h2
      omega
    · rintro rfl
      simpa using h1
  simp [hsup, gram]

end LegendreP2.Proofs.G13
