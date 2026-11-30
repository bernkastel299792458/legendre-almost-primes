import LegendreP2.Skeleton.Oscillation

/-! The nearest-integer decomposition in S2/TYPE_II.md §1, Lemma 1.
Counting uses separation only on the interval of increments. -/
namespace LegendreP2.Proofs.G19
noncomputable section
open scoped BigOperators

/-- Every integer between two members also belongs to the set. -/
abbrev Consecutive (T : Finset ℕ) : Prop :=
  ∀ i ∈ T, ∀ k ∈ T, ∀ n : ℕ, i ≤ n → n ≤ k → n ∈ T

/-- Either side of a single nearest-integer band. -/
def HalfStripEstimate (s : Finset ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ) : Prop :=
  ∀ (T : Finset ℕ) (j : ℕ) (η : ℝ), 0 < η → T ⊆ s → Consecutive T →
    ((∀ n ∈ T, η ≤ t n - j ∧ t n - j ≤ 1/2) ∨
     (∀ n ∈ T, η ≤ (j : ℝ) - t n ∧ (j : ℝ) - t n ≤ 1/2)) →
      ‖∑ n ∈ T, z n‖ ≤ 1/2 + 1/(Real.pi*η)

private theorem filter_consecutive {T : Finset ℕ} (hc : Consecutive T)
    {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i ∈ T, ∀ k ∈ T, ∀ n ∈ T, i ≤ n → n ≤ k → P i → P k → P n) :
    Consecutive (T.filter P) := by
  intro i hi k hk n hin hnk
  obtain ⟨hi, hPi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk, hPk⟩ := Finset.mem_filter.mp hk
  have hn := hc i hi k hk n hin hnk
  exact Finset.mem_filter.mpr ⟨hn, hP i hi k hk n hn hin hnk hPi hPk⟩

private theorem narrow_sum {s T : Finset ℕ} {t : ℕ → ℝ} {z : ℕ → ℂ}
    {lam lo hi : ℝ} (hlam : 0 < lam) (hwidth : lo ≤ hi) (hT : T ⊆ s)
    (hz : ∀ n, ‖z n‖ = 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → lam * ((j : ℝ)-i) ≤ t i - t j)
    (hrange : ∀ n ∈ T, lo ≤ t n ∧ t n ≤ hi) :
    ‖∑ n ∈ T, z n‖ ≤ 1 + (hi-lo)/lam := by
  classical
  have hnonneg := div_nonneg (sub_nonneg.mpr hwidth) hlam.le
  by_cases hne : T.Nonempty
  · let i := T.min' hne
    let j := T.max' hne
    have hiT : i ∈ T := T.min'_mem hne
    have hjT : j ∈ T := T.max'_mem hne
    have hij : i ≤ j := T.min'_le _ hjT
    have hsub : T ⊆ Finset.Icc i j := fun n hn =>
      Finset.mem_Icc.mpr ⟨T.min'_le _ hn, T.le_max' _ hn⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcard' : (T.card : ℝ) ≤ (j : ℝ) + 1 - i := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show T.card + i ≤ j + 1 by omega)
    have hgap : (j : ℝ) - i ≤ (hi-lo)/lam := by
      apply (le_div_iff₀ hlam).mpr
      rcases hij.eq_or_lt with heq | hlt
      · rw [heq, sub_self, zero_mul]
        linarith
      · have h := hsep i (hT hiT) j (hT hjT) hlt
        rw [mul_comm] at h
        linarith [(hrange i hiT).2, (hrange j hjT).1]
    calc
      ‖∑ n ∈ T, z n‖ ≤ ∑ n ∈ T, ‖z n‖ := norm_sum_le _ _
      _ = T.card := by simp [hz]
      _ ≤ _ := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    linarith

private theorem split_sum (T : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (z : ℕ → ℂ) :
    ‖∑ n ∈ T, z n‖ ≤ ‖∑ n ∈ T.filter P, z n‖ +
      ‖∑ n ∈ T.filter (fun n => ¬ P n), z n‖ := by
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not T P z]
  exact norm_add_le _ _

private theorem upper_cut {T : Finset ℕ} {t : ℕ → ℝ} {c : ℝ}
    (hc : Consecutive T)
    (hm : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → t j ≤ t i) :
    Consecutive (T.filter (fun n => c ≤ t n)) ∧
    Consecutive (T.filter (fun n => ¬ c ≤ t n)) := by
  constructor <;> apply filter_consecutive hc <;> intro i hi k hk n hn hin hnk hi' hk'
  · exact le_trans hk' (hm n hn k hk hnk)
  · exact fun h => hi' (le_trans h (hm i hi n hn hin))

private theorem zero_band {s T : Finset ℕ} {z : ℕ → ℂ} {t : ℕ → ℝ}
    {a lam δ : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hδ : 0 < δ)
    (hc : Consecutive T) (hT : T ⊆ s) (hz : ∀ n, ‖z n‖ = 1)
    (ht : ∀ n ∈ T, a ≤ t n ∧ t n ≤ 1/2)
    (hm : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → t j ≤ t i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → lam*((j:ℝ)-i) ≤ t i - t j)
    (hstrip : HalfStripEstimate s z t) :
    ‖∑ n ∈ T, z n‖ ≤ 3/2 + min (1/(Real.pi*a)) (δ/lam+1/(Real.pi*δ)) := by
  classical
  rw [add_min]
  apply le_min
  · have h := hstrip T 0 a ha hT hc (Or.inl (by simpa using ht))
    linarith
  · let P := fun n => δ ≤ t n
    let A := T.filter P
    let B := T.filter (fun n => ¬ P n)
    have hA : A ⊆ T := Finset.filter_subset _ _
    have hB : B ⊆ T := Finset.filter_subset _ _
    have h1 := hstrip A 0 δ hδ (hA.trans hT) (upper_cut (c := δ) hc hm).1
      (Or.inl (by
        intro n hn
        simpa using And.intro (Finset.mem_filter.mp hn).2 (ht n (hA hn)).2))
    have h2 := narrow_sum (lo := 0) (hi := δ) hlam hδ.le (hB.trans hT) hz hsep
      (by intro n hn; exact ⟨ha.le.trans (ht n (hB hn)).1,
            (lt_of_not_ge (Finset.mem_filter.mp hn).2).le⟩)
    have h := split_sum T P z
    change ‖∑ n ∈ T, z n‖ ≤ ‖∑ n ∈ A, z n‖ + ‖∑ n ∈ B, z n‖ at h
    rw [sub_zero] at h2
    linarith

private theorem other_band {s T : Finset ℕ} {z : ℕ → ℂ} {t : ℕ → ℝ}
    (j : ℕ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hc : Consecutive T) (hT : T ⊆ s) (hz : ∀ n, ‖z n‖ = 1)
    (ht : ∀ n ∈ T, (j : ℝ)-1/2 ≤ t n ∧ t n ≤ j+1/2)
    (hm : ∀ i ∈ T, ∀ k ∈ T, i ≤ k → t k ≤ t i)
    (hsep : ∀ i ∈ s, ∀ k ∈ s, i < k → lam*((k:ℝ)-i) ≤ t i - t k)
    (hstrip : HalfStripEstimate s z t) :
    ‖∑ n ∈ T, z n‖ ≤ 2 + 2*δ/lam + 2/(Real.pi*δ) := by
  classical
  let P := fun n => (j : ℝ)+δ ≤ t n
  let Q := fun n => t n ≤ (j : ℝ)-δ
  let A := T.filter P
  let B := T.filter (fun n => ¬P n)
  let L := B.filter Q
  let C := B.filter (fun n => ¬Q n)
  have hA : A ⊆ T := Finset.filter_subset _ _
  have hB : B ⊆ T := Finset.filter_subset _ _
  have hL : L ⊆ B := Finset.filter_subset _ _
  have hC : C ⊆ B := Finset.filter_subset _ _
  obtain ⟨hcA, hcB⟩ := upper_cut (c := (j : ℝ)+δ) hc hm
  have hcL : Consecutive L := by
    apply filter_consecutive hcB
    intro i hi k hk n hn hin hnk hi' hk'
    exact (hm i (hB hi) n (hB hn) hin).trans hi'
  have h1 := hstrip A j δ hδ (hA.trans hT) hcA (Or.inl (by
    intro n hn
    have hp : (j : ℝ)+δ ≤ t n := (Finset.mem_filter.mp hn).2
    constructor <;> linarith [(ht n (hA hn)).2]))
  have h2 := hstrip L j δ hδ ((hL.trans hB).trans hT) hcL (Or.inr (by
    intro n hn
    have hq : t n ≤ (j : ℝ)-δ := (Finset.mem_filter.mp hn).2
    constructor <;> linarith [(ht n (hB (hL hn))).1]))
  have h3 := narrow_sum (lo := (j : ℝ)-δ) (hi := (j : ℝ)+δ) hlam
    (by linarith) ((hC.trans hB).trans hT) hz hsep (by
      intro n hn
      exact ⟨(lt_of_not_ge (Finset.mem_filter.mp hn).2).le,
        (lt_of_not_ge (Finset.mem_filter.mp (hC hn)).2).le⟩)
  have h := split_sum T P z
  have h' := split_sum B Q z
  change ‖∑ n ∈ T, z n‖ ≤ ‖∑ n ∈ A, z n‖ + ‖∑ n ∈ B, z n‖ at h
  change ‖∑ n ∈ B, z n‖ ≤ ‖∑ n ∈ L, z n‖ + ‖∑ n ∈ C, z n‖ at h'
  have he : (j : ℝ)+δ-(j-δ) = 2*δ := by ring
  rw [he] at h3
  rw [show 2/(Real.pi*δ) = 2*(1/(Real.pi*δ)) by ring]
  linarith only [h, h', h1, h2, h3]

/-- Nearest-integer decomposition, before choosing the cutoff δ and
paying for the final lattice point (which has no following increment). -/
theorem separatedBands_bound (p q : ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ)
    (a b lam δ : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hlam : 0 < lam)
    (hδ : 0 < δ) (_hsδ : δ < 1/2) (hz : ∀ n, ‖z n‖ = 1)
    (ht : ∀ n ∈ Finset.Ico p q, a ≤ t n ∧ t n ≤ b)
    (hsep : ∀ i ∈ Finset.Ico p q, ∀ j ∈ Finset.Ico p q, i < j →
      lam*((j : ℝ)-i) ≤ t i - t j)
    (hstrip : HalfStripEstimate (Finset.Ico p q) z t) :
    ‖∑ n ∈ Finset.Ico p q, z n‖ ≤ 3/2 + min (1/(Real.pi*a)) (δ/lam+1/(Real.pi*δ))
      + (2*b)*(2+2*δ/lam+2/(Real.pi*δ)) := by
  classical
  let s := Finset.Ico p q
  let f := fun n => ⌊t n + 1/2⌋₊
  let K := ⌊b + 1/2⌋₊
  let T := fun j => s.filter (fun n => f n = j)
  let F := fun j => ∑ n ∈ T j, z n
  let cost := 2+2*δ/lam+2/(Real.pi*δ)
  have hm : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → t j ≤ t i := by
    intro i hi j hj hij
    rcases hij.eq_or_lt with heq | hlt
    · exact heq ▸ le_rfl
    · have h := hsep i hi j hj hlt
      have hh : (i : ℝ) ≤ j := by exact_mod_cast hlt.le
      linarith [mul_nonneg hlam.le (sub_nonneg.mpr hh)]
  have hT : ∀ j, T j ⊆ s := fun j => Finset.filter_subset _ _
  have hcons : Consecutive s := by
    intro i hi k hk n hin hnk
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1.trans hin,
      hnk.trans_lt (Finset.mem_Ico.mp hk).2⟩
  have hc : ∀ j, Consecutive (T j) := by
    intro j
    apply filter_consecutive hcons
    intro i hi k hk n hn hin hnk hi' hk'
    have h1 : f n ≤ f i := Nat.floor_mono (add_le_add (hm i hi n hn hin) le_rfl)
    have h2 : f k ≤ f n := Nat.floor_mono (add_le_add (hm n hn k hk hnk) le_rfl)
    exact le_antisymm (h1.trans_eq hi') (hk' ▸ h2)
  have hbounds : ∀ j, ∀ n ∈ T j, (j : ℝ)-1/2 ≤ t n ∧ t n ≤ j+1/2 := by
    intro j n hn
    have hpos : 0 ≤ t n + 1/2 := by linarith [(ht n (hT j hn)).1]
    have h1 := Nat.floor_le hpos
    have h2 := Nat.lt_floor_add_one (t n + 1/2)
    have he : f n = j := (Finset.mem_filter.mp hn).2
    change (f n : ℝ) ≤ _ at h1
    change _ < (f n : ℝ) + 1 at h2
    rw [he] at h1 h2
    constructor <;> linarith
  have h0 : ‖F 0‖ ≤ 3/2 + min (1/(Real.pi*a)) (δ/lam+1/(Real.pi*δ)) :=
    zero_band ha hlam hδ (hc 0) (hT 0) hz (by
      intro n hn
      exact ⟨(ht n (hT 0 hn)).1, by simpa using (hbounds 0 n hn).2⟩)
      (fun i hi j hj => hm i (hT _ hi) j (hT _ hj)) hsep hstrip
  have hj : ∀ j, ‖F j‖ ≤ cost := fun j => other_band j hlam hδ
    (hc j) (hT j) hz (hbounds j) (fun i hi k hk => hm i (hT _ hi) k (hT _ hk))
    hsep hstrip
  have hK : (K : ℝ) ≤ 2*b := by
    by_cases he : K = 0
    · rw [he, Nat.cast_zero]
      linarith
    · have h1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr he
      have h2 : (1 : ℝ) ≤ K := by exact_mod_cast h1
      have h3 : (K : ℝ) ≤ b+1/2 := Nat.floor_le (by linarith)
      linarith
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  have hmaps : ∀ n ∈ s, f n ∈ Finset.range (K+1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (add_le_add (ht n hn).2 le_rfl)))
  have hsplit : ∑ n ∈ s, z n = (∑ j ∈ Finset.range K, F (j+1)) + F 0 := by
    calc
      _ = ∑ j ∈ Finset.range (K+1), F j := (Finset.sum_fiberwise_of_maps_to hmaps z).symm
      _ = _ := Finset.sum_range_succ' F K
  have hsum : ‖∑ j ∈ Finset.range K, F (j+1)‖ ≤ (K : ℝ)*cost := calc
    _ ≤ ∑ j ∈ Finset.range K, ‖F (j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range K, cost := Finset.sum_le_sum (fun j _ => hj (j+1))
    _ = _ := by simp
  change ‖∑ n ∈ s, z n‖ ≤ _ + (2*b)*cost
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith [mul_le_mul_of_nonneg_right hK hcost])

end
end LegendreP2.Proofs.G19
