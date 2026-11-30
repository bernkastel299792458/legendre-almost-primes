import LegendreP2.Skeleton.Low

/-! S9 PROOF §6, the large-square half of L4.
For a fixed cofactor, two distinct multiples of squares cannot both belong to
the open window between consecutive squares. Charge the least prime factor
of each surviving cofactor at most once. -/

namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset
noncomputable section

/-- Any prime divisor gives an upper bound for the least-factor weight. -/
theorem greavesWeight_le_badPrice (k : Greaves) (hk : k.Valid) {m q : ℕ}
    (hm : m ≠ 1) (hq : q.Prime) (hd : q ∣ m) : k.w m.minFac ≤ badPriceAt k q := by
  have hmin : (0 : ℝ) < m.minFac := by exact_mod_cast (Nat.minFac_prime hm).pos
  have hle : (m.minFac : ℝ) ≤ q := by
    exact_mod_cast Nat.minFac_le_of_dvd hq.two_le hd
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log hmin hle)
    (Real.log_pos hk.base).le
  unfold Greaves.w badPriceAt
  apply le_trans _ (le_max_right _ _)
  exact min_le_min_left _ ((min_le_left _ _).trans (sub_le_sub_right hlog _))

private theorem noLargerSquare {n j p q : ℕ} (hj : 1 ≤ j) (hpq : p < q)
    (hlo : n^2 < j*p^2) (hhi : j*q^2 < (n+1)^2) : False := by
  have hj2 : j ≤ j^2 := by
    simpa only [sq, mul_one] using Nat.mul_le_mul_left j hj
  have hnp : n < j*p := by
    by_contra! h
    nlinarith only [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_right (p^2) hj2, hlo]
  have hp1 : p+1 ≤ q := hpq
  nlinarith only [Nat.mul_le_mul_left j (Nat.pow_le_pow_left hp1 2), hnp, hlo, hhi, hj]

private theorem cofactor_two_le {n j p : ℕ} (h : j*p^2 ∈ squareWindow n) : 2 ≤ j := by
  obtain ⟨hlo, hhi⟩ := mem_Ioo.mp h
  by_contra! hj
  interval_cases j
  · simp at hlo
  · simp only [one_mul] at hlo hhi
    by_cases hp : p ≤ n
    · exact (Nat.not_lt.mpr (Nat.pow_le_pow_left hp 2)) hlo
    · exact (Nat.not_lt.mpr (Nat.pow_le_pow_left (show n+1 ≤ p by omega) 2)) hhi

theorem largeSquare_sum_le (n T : ℕ) (k : Greaves) (hk : k.Valid) (S : Finset ℕ)
    (P : ℕ → ℕ) (hwin : ∀ m ∈ S, m ∈ squareWindow n)
    (hp : ∀ m ∈ S, T < P m ∧ P m ^ 2 ∣ m)
    (hrough : ∀ m ∈ S, ∀ q ∈ m.primeFactors, k.z ≤ (q : ℝ)) :
    (∑ m ∈ S, max 0 (k.w m.minFac)) ≤
      ∑ j ∈ (Finset.Icc 2 ((n^2+2*n)/(T+1)^2)).filter
        (fun j : ℕ => k.z ≤ (j.minFac : ℝ)), badPriceAt k j.minFac := by
  classical
  let J (m : ℕ) := m / P m ^ 2
  have heq (m : ℕ) (hm : m ∈ S) : J m * P m ^ 2 = m := Nat.div_mul_cancel (hp m hm).2
  have hw (m : ℕ) (hm : m ∈ S) : J m * P m ^ 2 ∈ squareWindow n := by
    rw [heq m hm]
    exact hwin m hm
  have htwo (m : ℕ) (hm : m ∈ S) : 2 ≤ J m := cofactor_two_le (hw m hm)
  have hprime (m : ℕ) (hm : m ∈ S) : (J m).minFac.Prime :=
    Nat.minFac_prime (by have := htwo m hm; omega)
  have hdvd (m : ℕ) (hm : m ∈ S) : (J m).minFac ∣ m := by
    exact (Nat.minFac_dvd _).trans ⟨P m^2, (heq m hm).symm⟩
  apply sum_le_sum_of_injOn J
  · intro a ha b hb hab
    have ha' := mem_Ioo.mp (hw a ha)
    have hb' := mem_Ioo.mp (hw b hb)
    rw [← hab] at hb'
    rcases lt_trichotomy (P a) (P b) with hp' | hp' | hp'
    · exact (noLargerSquare (by have := htwo a ha; omega) hp' ha'.1 hb'.2).elim
    · rw [← heq a ha, ← heq b hb, hab, hp']
    · exact (noLargerSquare (by have := htwo a ha; omega) hp' hb'.1 ha'.2).elim
  · intro j hmem
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hmem
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp (hwin m hm)
    rw [show (n+1)^2 = n^2+2*n+1 by ring] at hhi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨htwo m hm, ?_⟩, ?_⟩
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        J m * (T+1)^2 ≤ J m * P m^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hp m hm).1 2)
        _ = m := heq m hm
        _ ≤ n^2+2*n := by omega
    · exact hrough m hm _ (Nat.mem_primeFactors.mpr ⟨hprime m hm, hdvd m hm, by omega⟩)
  · intro m hm
    apply max_le (le_max_left _ _)
    apply greavesWeight_le_badPrice k hk _ (hprime m hm) (hdvd m hm)
    have hj := htwo m hm
    have hP := (hp m hm).1
    have h1 : 1 ≤ P m ^ 2 := Nat.pow_le_pow_left (show 1 ≤ P m by omega) 2
    have hmul := Nat.mul_le_mul_left (J m) h1
    rw [heq m hm, mul_one] at hmul
    omega
  · intro j _ _
    exact le_max_left _ _

end
end LegendreP2.Proofs.G24
