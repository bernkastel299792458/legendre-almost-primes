import LegendreP2.Skeleton.SieveSquare

/-! K3, S1 SINGLETON (1): exact finite-prefix floors for the full-support Selberg Gram sum.

`walk R S L d f` enumerates, depth first, the products `d * m` (m a product of a sub-list of the
sorted prime list `L`) below `R` and adds `⌊S / f⌋` with `f = φ(d·m)`.  Because every term is
nonnegative, dropping products (by pruning or by an incomplete prime list) can only lower the sum,
so the theorem `walk_floor` below needs only: `L` strictly increasing and consisting of primes.
The kernel then evaluates `walk` on natural numbers only (no rationals). -/

noncomputable section
open Finset LegendreP2.Skeleton
namespace LegendreP2.Proofs.K3

/-- Depth-first scaled lower sum (natural numbers only).  Written with the list recursor and
`Nat.blt` so that the kernel evaluates it without structural-recursion overhead. -/
def walk (R S : ℕ) (L : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ f => S / f)
    (fun p _ ih d f => cond (Nat.blt (d * p) R) (ih d f + ih (d * p) (f * (p - 1))) (S / f)) L

theorem walk_nil (R S d f : ℕ) : walk R S [] d f = S / f := rfl

theorem walk_cons_lt (R S p : ℕ) (L : List ℕ) (d f : ℕ) (h : d * p < R) :
    walk R S (p :: L) d f = walk R S L d f + walk R S L (d * p) (f * (p - 1)) := by
  show cond (Nat.blt (d * p) R) _ _ = _
  rw [Nat.blt_eq.mpr h]
  rfl

theorem walk_cons_ge (R S p : ℕ) (L : List ℕ) (d f : ℕ) (h : ¬ d * p < R) :
    walk R S (p :: L) d f = S / f := by
  show cond (Nat.blt (d * p) R) _ _ = _
  have : Nat.blt (d * p) R = false := by
    cases hb : Nat.blt (d * p) R
    · rfl
    · exact absurd (Nat.blt_eq.mp hb) h
  rw [this]
  rfl

/-- Products of sub-lists. -/
def subProds : List ℕ → Finset ℕ
  | [] => {1}
  | p :: L => subProds L ∪ (subProds L).image (p * ·)

private theorem subProds_prop (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·)) :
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

theorem one_mem_subProds : ∀ L : List ℕ, (1 : ℕ) ∈ subProds L
  | [] => by simp [subProds]
  | _ :: L => mem_union.mpr (Or.inl (one_mem_subProds L))

private theorem not_dvd_of_sub (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·))
    (p : ℕ) (pp : p.Prime) (hlt : ∀ q ∈ L, p < q) : ∀ m ∈ subProds L, ¬ p ∣ m := by
  intro m hm hd
  have := (subProds_prop L hp hL m hm).2.2 p pp hd
  have := hlt p this
  omega

/-- Soundness of the depth-first sum relative to the sub-list products. -/
theorem walk_le (R S : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·)) :
    ∀ d : ℕ, 0 < d → Squarefree d → (∀ q ∈ L, ¬ q ∣ d) → d < R →
      (walk R S L d (Nat.totient d) : ℝ) ≤
        S * ∑ m ∈ (subProds L).filter (fun m => d * m < R), ((Nat.totient (d * m) : ℕ) : ℝ)⁻¹ := by
  induction L with
  | nil =>
    intro d hd _ _ hdR
    rw [walk_nil]
    simp only [subProds]
    rw [filter_singleton, if_pos (show d * 1 < R by simpa using hdR), sum_singleton, mul_one]
    have ht : 0 < Nat.totient d := Nat.totient_pos.mpr hd
    calc ((S / Nat.totient d : ℕ) : ℝ) ≤ (S : ℝ) / (Nat.totient d : ℝ) := Nat.cast_div_le
      _ = _ := by rw [div_eq_mul_inv]
  | cons p L ih =>
    intro d hd hsq hcop hdR
    have hp' : ∀ q ∈ L, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hL' := List.pairwise_cons.mp hL
    have pp := hp p List.mem_cons_self
    have hcop' : ∀ q ∈ L, ¬ q ∣ d := fun q hq => hcop q (List.mem_cons_of_mem _ hq)
    have pnd : ¬ p ∣ d := hcop p List.mem_cons_self
    have pns := not_dvd_of_sub L hp' hL'.2 p pp hL'.1
    have hnonneg : ∀ m ∈ subProds (p :: L), 0 ≤ ((Nat.totient (d * m) : ℕ) : ℝ)⁻¹ :=
      fun _ _ => by positivity
    have one_mem : (1 : ℕ) ∈ subProds (p :: L) := one_mem_subProds _
    -- the sum always contains the term m = 1
    have base : ((S / Nat.totient d : ℕ) : ℝ) ≤
        S * ∑ m ∈ (subProds (p :: L)).filter (fun m => d * m < R),
          ((Nat.totient (d * m) : ℕ) : ℝ)⁻¹ := by
      have hmem : (1 : ℕ) ∈ (subProds (p :: L)).filter (fun m => d * m < R) :=
        mem_filter.mpr ⟨one_mem, by simpa using hdR⟩
      have hsingle := single_le_sum (fun m hm => hnonneg m (mem_filter.mp hm).1) hmem
      simp only [mul_one] at hsingle
      calc ((S / Nat.totient d : ℕ) : ℝ) ≤ (S : ℝ) / (Nat.totient d : ℝ) := Nat.cast_div_le
        _ = S * ((Nat.totient d : ℕ) : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
    by_cases hlt : d * p < R
    · rw [walk_cons_lt R S p L d _ hlt]
      -- split the products by divisibility by p
      have hcopd : Nat.Coprime d p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd pp).mpr pnd)
      have hsq' : Squarefree (d * p) := by
        rw [Nat.squarefree_mul_iff]; exact ⟨hcopd, hsq, pp.squarefree⟩
      have hcop2 : ∀ q ∈ L, ¬ q ∣ d * p := by
        intro q hq hd'
        rcases (Nat.Prime.dvd_mul (hp' q hq)).mp hd' with h | h
        · exact hcop' q hq h
        · have := (Nat.prime_dvd_prime_iff_eq (hp' q hq) pp).mp h
          have := hL'.1 q hq
          omega
      have htot : Nat.totient (d * p) = Nat.totient d * (p - 1) := by
        rw [Nat.totient_mul hcopd, Nat.totient_prime pp]
      have i1 := ih hp' hL'.2 d hd hsq hcop' hdR
      have i2 := ih hp' hL'.2 (d * p) (Nat.mul_pos hd pp.pos) hsq' hcop2 hlt
      rw [htot] at i2
      have hdisj : Disjoint (subProds L) ((subProds L).image (p * ·)) := by
        rw [disjoint_left]
        intro m hm hm'
        obtain ⟨m', _, rfl⟩ := mem_image.mp hm'
        exact pns _ hm (dvd_mul_right p m')
      have hinj : Set.InjOn (p * ·) ↑((subProds L).filter (fun m => d * (p * m) < R)) :=
        fun a _ b _ h => Nat.eq_of_mul_eq_mul_left pp.pos h
      have split : ∑ m ∈ (subProds (p :: L)).filter (fun m => d * m < R),
            ((Nat.totient (d * m) : ℕ) : ℝ)⁻¹ =
          ∑ m ∈ (subProds L).filter (fun m => d * m < R), ((Nat.totient (d * m) : ℕ) : ℝ)⁻¹ +
          ∑ m ∈ (subProds L).filter (fun m => d * p * m < R),
            ((Nat.totient (d * p * m) : ℕ) : ℝ)⁻¹ := by
        simp only [subProds]
        rw [filter_union, sum_union (disjoint_filter_filter hdisj), filter_image,
          sum_image hinj]
        congr 1
        apply sum_congr (by ext m; simp [mul_assoc]) (fun m _ => by rw [mul_assoc])
      rw [split, mul_add]
      push_cast
      exact add_le_add i1 i2
    · rw [walk_cons_ge R S p L d _ hlt]
      exact base

/-- Products of sub-lists of a strictly increasing prime list are squarefree. -/
theorem subProds_support (R : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·)) :
    (subProds L).filter (fun m => 1 * m < R) ⊆ gramSupport (R : ℝ) R := by
  intro m hm
  obtain ⟨hm, hR⟩ := mem_filter.mp hm
  obtain ⟨h0, hsq, _⟩ := subProds_prop L hp hL m hm
  rw [one_mul] at hR
  simp only [gramSupport, mem_filter, mem_range, Nat.ceil_natCast]
  refine ⟨hR, h0, hsq, fun q hq => ?_⟩
  have := Nat.le_of_mem_primeFactors hq
  exact_mod_cast (lt_of_le_of_lt this hR)

/-- Main soundness: a kernel-checked inequality `g * S ≤ walk R S L 1 1` gives `g ≤ G(R)`. -/
theorem walk_floor (R S : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·))
    (hR : 1 < R) (hS : 0 < S) (g : ℚ) (hg : g * S ≤ walk R S L 1 1) :
    (g : ℝ) ≤ gram (gramSupport (R : ℝ) R) := by
  have hw := walk_le R S L hp hL 1 one_pos squarefree_one
    (fun q hq hd => (hp q hq).one_lt.ne' (Nat.dvd_one.mp hd)) hR
  rw [Nat.totient_one] at hw
  have hsub := sum_le_sum_of_subset_of_nonneg (subProds_support R L hp hL)
    (f := fun m => ((Nat.totient m : ℕ) : ℝ)⁻¹) (fun _ _ _ => by positivity)
  simp only [one_mul] at hw hsub
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hg' : (g : ℝ) * S ≤ walk R S L 1 1 := by exact_mod_cast hg
  have key : (g : ℝ) * S ≤ S * gram (gramSupport (R : ℝ) R) := by
    refine hg'.trans (hw.trans (mul_le_mul_of_nonneg_left ?_ hS'.le))
    simpa [gram] using hsub
  nlinarith

/-- Natural-number form used by the generated tables: `W ≤ walk R S L 1 1` gives `W/S ≤ G(R)`. -/
theorem walk_floor_nat (R S W : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hL : L.Pairwise (· < ·))
    (hR : 1 < R) (hS : 0 < S) (hW : W ≤ walk R S L 1 1) :
    ((W : ℚ) / S : ℝ) ≤ gram (gramSupport (R : ℝ) R) := by
  have hS' : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have e := walk_floor R S L hp hL hR hS ((W : ℚ) / S) (by
    rw [div_mul_cancel₀ _ hS']; exact_mod_cast hW)
  exact_mod_cast e

/-- One step of the top-level chain: split off the products whose least prime is `P[i]`. -/
theorem walk_step (R S : ℕ) (P : List ℕ) (i : ℕ) (hpos : 0 < P.getD i 0) (hR : P.getD i 0 < R) :
    walk R S (P.drop i) 1 1 =
      walk R S (P.drop (i+1)) 1 1 + walk R S (P.drop (i+1)) (P.getD i 0) (P.getD i 0 - 1) := by
  have hi : i < P.length := by
    by_contra h
    rw [List.getD_eq_default _ _ (by omega)] at hpos
    omega
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi] at *
  rw [walk_cons_lt R S _ _ 1 1 (by simpa using hR)]
  simp only [one_mul]

end LegendreP2.Proofs.K3
