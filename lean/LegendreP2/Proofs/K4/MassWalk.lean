import LegendreP2.Proofs.K3.Walk
import LegendreP2.Proofs.G15.Price

/-! K4.  Exact upper bounds for the wheel-class masses `massQ R R 1 d` (G15 `Price`) at small radii,
used to extend the phase-merged first-moment tariff (S8 PHASE8 §2, K2 `PhaseTariff.phase_cap`) below
R = 5000.

`mwalk R S L x n e` enumerates, depth first, the products `x * m` (m a product of a sub-list of the
sorted prime list `L`) below `R` and adds `⌈S * n / e⌉`, where `n / e = weightQ 1 (x*m)` is carried along.
Every term is rounded up, and pruning at the first `x * p ≥ R` is exact because `L` is increasing, so
`S * Σ weightQ ≤ mwalk`.  `mass_le_sub` shows that the class `gcd(u,210) = d` of the support is covered by
`d * subProds L` as soon as `L` contains every prime in `[11, R)` (completeness), giving
`S * massQ R R 1 d ≤ mwalk R S L d n_d e_d`.  The kernel evaluates `mwalk` on natural numbers only. -/

noncomputable section
open Finset
namespace LegendreP2.Proofs.K4
open LegendreP2.Proofs.G15 LegendreP2.Proofs.K3

/-- Depth-first scaled upper sum (natural numbers only, list recursor). -/
def mwalk (R S : ℕ) (L : List ℕ) : ℕ → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ n e => (S * n + e - 1) / e)
    (fun p _ ih x n e => cond (Nat.blt (x * p) R)
      (ih x n e + ih (x * p) (n * (1 + p * p)) (e * (p - 1))) ((S * n + e - 1) / e)) L

theorem mwalk_nil (R S x n e : ℕ) : mwalk R S [] x n e = (S * n + e - 1) / e := rfl

theorem mwalk_cons_lt (R S p : ℕ) (L : List ℕ) (x n e : ℕ) (h : x * p < R) :
    mwalk R S (p :: L) x n e =
      mwalk R S L x n e + mwalk R S L (x * p) (n * (1 + p * p)) (e * (p - 1)) := by
  show cond (Nat.blt (x * p) R) _ _ = _
  rw [Nat.blt_eq.mpr h]
  rfl

theorem mwalk_cons_ge (R S p : ℕ) (L : List ℕ) (x n e : ℕ) (h : ¬ x * p < R) :
    mwalk R S (p :: L) x n e = (S * n + e - 1) / e := by
  show cond (Nat.blt (x * p) R) _ _ = _
  have : Nat.blt (x * p) R = false := by
    cases hb : Nat.blt (x * p) R
    · rfl
    · exact absurd (Nat.blt_eq.mp hb) h
  rw [this]
  rfl

theorem ceil_ge (S n e : ℕ) (he : 0 < e) : (S : ℚ) * ((n : ℚ) / e) ≤ (((S * n + e - 1) / e : ℕ) : ℚ) := by
  have h1 := Nat.lt_div_mul_add (a := S * n + e - 1) he
  have h2 : S * n ≤ (S * n + e - 1) / e * e := by omega
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  rw [← mul_div_assoc, div_le_iff₀ he']
  exact_mod_cast h2

theorem weight_nonneg (u : ℕ) : 0 ≤ weightQ 1 u := by
  unfold weightQ
  apply prod_nonneg
  intro p hp
  have h : (2 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg (by positivity) (by linarith)

theorem weight_mul_prime (x p : ℕ) (hx : 0 < x) (pp : p.Prime) (hpx : ¬ p ∣ x) :
    weightQ 1 (x * p) = weightQ 1 x * ((1 + (p : ℚ) * p) / ((p : ℚ) - 1)) := by
  unfold weightQ
  have hnot : p ∉ x.primeFactors := fun h => hpx (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hx.ne' pp.ne_zero, pp.primeFactors, union_comm, ← insert_eq,
    prod_insert hnot, mul_comm]
  ring

/-! ### Sub-list products (local copies of the private facts in `K3.Walk`) -/

theorem subProds_facts (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·)) :
    ∀ m ∈ subProds L, 0 < m ∧ Squarefree m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∈ L := by
  induction L with
  | nil =>
    intro m hm
    simp only [subProds, mem_singleton] at hm
    subst hm
    exact ⟨one_pos, squarefree_one, fun q hq hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hq.two_le; omega)⟩
  | cons p L ih =>
    have hp' : ∀ q ∈ L, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hL' := (List.pairwise_cons.mp hL)
    have ih' := ih hp' hL'.2
    intro m hm
    simp only [subProds, mem_union, mem_image] at hm
    rcases hm with hm | ⟨m', hm', rfl⟩
    · obtain ⟨a, b, c⟩ := ih' m hm
      exact ⟨a, b, fun q hq hd => List.mem_cons_of_mem _ (c q hq hd)⟩
    · obtain ⟨a, b, c⟩ := ih' m' hm'
      have pp := hp p List.mem_cons_self
      have pnd : ¬ p ∣ m' := by
        intro hd
        have := hL'.1 p (c p pp hd)
        omega
      refine ⟨Nat.mul_pos pp.pos a, ?_, ?_⟩
      · rw [Nat.squarefree_mul_iff]
        exact ⟨(Nat.Prime.coprime_iff_not_dvd pp).mpr pnd, pp.squarefree, b⟩
      · intro q hq hd
        rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq hq pp).mp h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (c q hq h)

/-- Completeness: a squarefree number whose prime factors all lie in `L` is a sub-list product. -/
theorem mem_subProds_of (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) :
    ∀ m : ℕ, 0 < m → Squarefree m → (∀ q : ℕ, q.Prime → q ∣ m → q ∈ L) → m ∈ subProds L := by
  induction L with
  | nil =>
    intro m hm _ hq
    have : m = 1 := by
      by_contra h1
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h1
      exact absurd (hq q hqp hqd) (by simp)
    subst this
    simp [subProds]
  | cons p L ih =>
    have hp' : ∀ q ∈ L, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have pp := hp p List.mem_cons_self
    intro m hm hsq hq
    simp only [subProds, mem_union, mem_image]
    by_cases hpm : p ∣ m
    · right
      obtain ⟨k, rfl⟩ := hpm
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      have hsk : Squarefree k := hsq.squarefree_of_dvd (dvd_mul_left k p)
      have pk : ¬ p ∣ k := by
        intro h
        obtain ⟨j, rfl⟩ := h
        have := hsq p ⟨j, by ring⟩
        exact pp.not_isUnit (by simpa using this)
      refine ⟨k, ih hp' k hk hsk fun q hqp hqd => ?_, rfl⟩
      rcases List.mem_cons.mp (hq q hqp (dvd_mul_of_dvd_right hqd p)) with h | h
      · subst h; exact absurd hqd pk
      · exact h
    · left
      refine ih hp' m hm hsq fun q hqp hqd => ?_
      rcases List.mem_cons.mp (hq q hqp hqd) with h | h
      · subst h; exact absurd hqd hpm
      · exact h

theorem subProds_ge (p : ℕ) (L : List ℕ) (hp : ∀ q ∈ p :: L, q.Prime)
    (hL : (p :: L).Pairwise (· < ·)) : ∀ m ∈ subProds (p :: L), m ≠ 1 → p ≤ m := by
  intro m hm h1
  obtain ⟨m0, _, hq⟩ := subProds_facts (p :: L) hp hL m hm
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h1
  have hqL := hq q hqp hqd
  have hpq : p ≤ q := by
    rcases List.mem_cons.mp hqL with h | h
    · exact h.ge
    · exact ((List.pairwise_cons.mp hL).1 q h).le
  exact hpq.trans (Nat.le_of_dvd m0 hqd)

/-! ### Soundness of the upper walk -/

theorem mwalk_le (R S : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·)) :
    ∀ x n e : ℕ, 0 < x → 0 < e → (∀ q ∈ L, ¬ q ∣ x) → weightQ 1 x = (n : ℚ) / e → x < R →
      (S : ℚ) * ∑ m ∈ (subProds L).filter (fun m => x * m < R), weightQ 1 (x * m) ≤
        (mwalk R S L x n e : ℚ) := by
  induction L with
  | nil =>
    intro x n e _ he _ hw hxR
    rw [mwalk_nil]
    simp only [subProds]
    rw [filter_singleton, if_pos (show x * 1 < R by simpa using hxR), sum_singleton, mul_one, hw]
    exact ceil_ge S n e he
  | cons p L ih =>
    intro x n e hx he hcop hw hxR
    have hp' : ∀ q ∈ L, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hL' := List.pairwise_cons.mp hL
    have pp := hp p List.mem_cons_self
    have hcop' : ∀ q ∈ L, ¬ q ∣ x := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have pnd : ¬ p ∣ x := hcop p List.mem_cons_self
    have pns : ∀ m ∈ subProds L, ¬ p ∣ m := by
      intro m hm hd
      have := (subProds_facts L hp' hL'.2 m hm).2.2 p pp hd
      have := hL'.1 p this
      omega
    by_cases hlt : x * p < R
    · rw [mwalk_cons_lt R S p L x n e hlt]
      have hcop2 : ∀ q ∈ L, ¬ q ∣ x * p := by
        intro q hq hd'
        rcases (Nat.Prime.dvd_mul (hp' q hq)).mp hd' with h | h
        · exact hcop' q hq h
        · have := (Nat.prime_dvd_prime_iff_eq (hp' q hq) pp).mp h
          have := hL'.1 q hq
          omega
      have hp1 : 1 ≤ p := pp.one_le
      have hw2 : weightQ 1 (x * p) = ((n * (1 + p * p) : ℕ) : ℚ) / ((e * (p - 1) : ℕ) : ℚ) := by
        rw [weight_mul_prime x p hx pp pnd, hw]
        have hp2 : (1 : ℚ) < p := by exact_mod_cast pp.one_lt
        have hpe : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp1]; simp
        push_cast [Nat.cast_mul, hpe]
        rw [div_mul_div_comm]
      have he2 : 0 < e * (p - 1) := Nat.mul_pos he (by have := pp.two_le; omega)
      have i1 := ih hp' hL'.2 x n e hx he hcop' hw hxR
      have i2 := ih hp' hL'.2 (x * p) _ _ (Nat.mul_pos hx pp.pos) he2 hcop2 hw2 hlt
      have hdisj : Disjoint (subProds L) ((subProds L).image (p * ·)) := by
        rw [disjoint_left]
        intro m hm hm'
        obtain ⟨m', _, rfl⟩ := mem_image.mp hm'
        exact pns _ hm (dvd_mul_right p m')
      have hinj : Set.InjOn (p * ·) ↑((subProds L).filter (fun m => x * (p * m) < R)) :=
        fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pp.pos h
      have split : ∑ m ∈ (subProds (p :: L)).filter (fun m => x * m < R), weightQ 1 (x * m) =
          ∑ m ∈ (subProds L).filter (fun m => x * m < R), weightQ 1 (x * m) +
          ∑ m ∈ (subProds L).filter (fun m => x * p * m < R), weightQ 1 (x * p * m) := by
        simp only [subProds]
        rw [filter_union, sum_union (disjoint_filter_filter hdisj), filter_image,
          sum_image hinj]
        congr 1
        apply sum_congr (by ext m; simp [mul_assoc]) (fun m _ => by rw [mul_assoc])
      rw [split, mul_add]
      push_cast
      exact add_le_add i1 i2
    · rw [mwalk_cons_ge R S p L x n e hlt]
      have hsub : (subProds (p :: L)).filter (fun m => x * m < R) ⊆ {1} := by
        intro m hm
        obtain ⟨hm, hmR⟩ := mem_filter.mp hm
        rw [mem_singleton]
        by_contra h1
        have := subProds_ge p L hp hL m hm h1
        have : x * p ≤ x * m := Nat.mul_le_mul_left x this
        omega
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun m => weightQ 1 (x * m)) (fun _ _ _ => weight_nonneg _)
      rw [sum_singleton, mul_one, hw] at hle
      exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg S)).trans (ceil_ge S n e he)

/-! ### The wheel class is covered by `d * subProds L` -/

theorem mass_le_sub (R d : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime)
    (hcomp : ∀ q : ℕ, q.Prime → 11 ≤ q → q < R → q ∈ L) (hd : d ∣ 210) :
    massQ R R 1 d ≤ ∑ m ∈ (subProds L).filter (fun m => d * m < R), weightQ 1 (d * m) := by
  unfold massQ
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hsub : (priceSupport R R).filter (fun u => u.gcd 210 = d) ⊆
      ((subProds L).filter (fun m => d * m < R)).image (d * ·) := by
    intro u hu
    obtain ⟨hs, hh⟩ := mem_filter.mp hu
    obtain ⟨hR, hu0, hsf, _⟩ := mem_filter.mp hs
    have hR' := mem_range.mp hR
    have hdu : d ∣ u := hh ▸ Nat.gcd_dvd_left u 210
    have hc : (u / d).Coprime 210 := by
      rw [← hh]; exact Nat.coprime_div_gcd_of_squarefree hsf (by decide)
    have eq := Nat.mul_div_cancel' hdu
    have hv0 : 0 < u / d := Nat.div_pos (Nat.le_of_dvd hu0 hdu) hd0
    refine mem_image.mpr ⟨u / d, mem_filter.mpr ⟨?_, by rw [eq]; exact hR'⟩, eq⟩
    refine mem_subProds_of L hp (u / d) hv0 (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hdu)) ?_
    intro q hq hqd
    have hqu : q ∣ u := hqd.trans (Nat.div_dvd_of_dvd hdu)
    refine hcomp q hq ?_ ((Nat.le_of_dvd hu0 hqu).trans_lt hR')
    have hqc : q.Coprime 210 := Nat.Coprime.coprime_dvd_left hqd hc
    by_contra h11
    have h2 := hq.two_le
    interval_cases q <;> exact absurd hqc (by decide)
  have hinj : Set.InjOn (d * ·) ↑((subProds L).filter (fun m => d * m < R)) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd0 h
  calc ∑ u ∈ (priceSupport R R).filter (fun u => u.gcd 210 = d), weightQ 1 u
      ≤ ∑ u ∈ ((subProds L).filter (fun m => d * m < R)).image (d * ·), weightQ 1 u :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_nonneg _)
    _ = _ := sum_image hinj

/-- Scaled class-mass bound from a checked walk. -/
theorem mass_le_walk (R S d n e : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime)
    (hL : L.Pairwise (· < ·)) (hcomp : ∀ q : ℕ, q.Prime → 11 ≤ q → q < R → q ∈ L)
    (hd : d ∣ 210) (hdR : d < R) (hcop : ∀ q ∈ L, ¬ q ∣ 210) (he : 0 < e)
    (hw : weightQ 1 d = (n : ℚ) / e) :
    (S : ℚ) * massQ R R 1 d ≤ (mwalk R S L d n e : ℚ) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  refine (mul_le_mul_of_nonneg_left (mass_le_sub R d L hp hcomp hd) (Nat.cast_nonneg S)).trans ?_
  exact mwalk_le R S L hp hL d n e hd0 he (fun q hq hqd => hcop q hq (hqd.trans hd)) hw hdR

end LegendreP2.Proofs.K4
