import LegendreP2.Proofs.G10.Layers

/-! R23, R1 audit_hybrid §2. Remove the largest prime in an actual
first-failure chain. The first test is strict, the remaining tests change
parity, and the Euler factor below the terminal prime is preserved. -/

noncomputable section
open Finset MeasureTheory Classical
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

def otherSide : TreeSide → TreeSide
  | .lower => .upper
  | .upper => .lower

private theorem tested_succ (side : TreeSide) (i : ℕ) :
    tested side (i+1) ↔ tested (otherSide side) i := by
  cases side <;> simp only [tested, otherSide, Nat.even_iff, Nat.odd_iff] <;> omega

/-- On passing the first test, the child receives the budget `d - t p`. -/
theorem kept_insert_largest (side : TreeSide) (t : ℕ → ℝ) (d : ℝ)
    (p : ℕ) (S : Finset ℕ) (hlt : ∀ q ∈ S, q < p) :
    kept side t (Real.exp d) (insert p S) ↔
      (tested side 1 → 3*t p < d) ∧ kept (otherSide side) t (Real.exp (d-t p)) S := by
  classical
  have hpp : (insert p S).filter (p < ·) = ∅ := by
    apply filter_false_of_mem
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact lt_irrefl _
    · exact (hlt q hq).not_gt
  have hchild (q : ℕ) (hq : q ∈ S) :
      (insert p S).filter (q < ·) = insert p (S.filter (q < ·)) := by
    rw [filter_insert, if_pos (hlt q hq)]
  have hnot (q : ℕ) : p ∉ S.filter (q < ·) :=
    fun h => (lt_irrefl p) (hlt p (mem_filter.mp h).1)
  unfold kept
  simp only [Real.log_exp]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [hpp] using h p (mem_insert_self p S)
    · intro q hq htest
      have hh := h q (mem_insert_of_mem hq)
      rw [hchild q hq, card_insert_of_notMem (hnot q), sum_insert (hnot q)] at hh
      have := hh ((tested_succ side _).mpr htest)
      linarith
  · rintro ⟨hhead, hrest⟩ q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa [hpp] using hhead
    · rw [hchild q hq, card_insert_of_notMem (hnot q), sum_insert (hnot q)]
      intro htest
      have := hrest q hq ((tested_succ side _).mp htest)
      linarith

/-- For a nonempty child, removal of its largest predecessor multiplies
the terminal weight by `1/p`. An atom at a failed first test is excluded. -/
theorem boundaryTerm_insert_largest (side : TreeSide) (P S : Finset ℕ) (p : ℕ)
    (t : ℕ → ℝ) (d : ℝ) (hne : S.Nonempty) (hlt : ∀ q ∈ S, q < p) :
    boundaryTerm side P (insert p S) (Real.exp d) t =
      if tested side 1 → 3*t p < d then
        boundaryTerm (otherSide side) (P.filter (· < p)) S (Real.exp (d-t p)) t / p
      else 0 := by
  classical
  let m := S.min' hne
  have hm : m ∈ S := S.min'_mem _
  have hmp := hlt m hm
  have hmin : (insert p S).min' (insert_nonempty p S) = m := by
    apply (min'_eq_iff ..).mpr
    refine ⟨mem_insert_of_mem hm, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hmp.le
    · exact S.min'_le q hq
  have hlow : (P.filter (· < p)).filter (· < m) = P.filter (· < m) := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hmp⟩, h.2⟩⟩
  have hp : p ∉ S := fun h => (lt_irrefl p) (hlt _ h)
  have hes (q : ℕ) (hq : q ∈ S.erase m) : q < p := hlt _ (mem_erase.mp hq).2
  unfold boundaryTerm
  rw [dif_pos (insert_nonempty p S), dif_pos hne]
  change (if ¬ kept side t (Real.exp d) (insert p S) ∧
       kept side t (Real.exp d) ((insert p S).erase ((insert p S).min' _)) then _ else 0) = _
  rw [hmin, erase_insert_of_ne hmp.ne', kept_insert_largest side t d p S hlt,
    kept_insert_largest side t d p (S.erase m) hes, prod_insert hp]
  change _ = if tested side 1 → 3*t p < d then
    (if ¬ kept (otherSide side) t (Real.exp (d-t p)) S ∧
      kept (otherSide side) t (Real.exp (d-t p)) (S.erase m) then
      (∏ q ∈ (P.filter (· < p)).filter (· < m), (1-1/(q:ℝ))) /
        (∏ q ∈ S, (q:ℝ)) else 0) / p else 0
  rw [hlow]
  by_cases h : tested side 1 → 3*t p < d
  · simp only [propext (iff_true_intro h), true_and, ite_true]
    split <;> rename_i hcond <;> simp [hcond, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · simp [h]

private theorem sum_by_largest (P : Finset ℕ) (j : ℕ) (F : Finset ℕ → ℝ) :
    (∑ S ∈ P.powersetCard (j+1), F S) =
      ∑ p ∈ P, ∑ S ∈ (P.filter (· < p)).powersetCard j, F (insert p S) := by
  classical
  rw [sum_sigma']
  symm
  apply sum_bij (fun ps _ => insert ps.1 ps.2)
  · rintro ⟨p,S⟩ h
    obtain ⟨hp, hS⟩ := mem_sigma.mp h
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hS
    have hn : p ∉ S := fun hmem => (lt_irrefl p) (mem_filter.mp (hsub hmem)).2
    exact mem_powersetCard.mpr ⟨insert_subset hp (hsub.trans (filter_subset _ _)),
      by simpa [hn] using hc⟩
  · rintro ⟨p,S⟩ h ⟨q,T⟩ h' he
    obtain ⟨hS,_⟩ := mem_powersetCard.mp (mem_sigma.mp h).2
    obtain ⟨hT,_⟩ := mem_powersetCard.mp (mem_sigma.mp h').2
    change insert p S = insert q T at he
    have hmax (a b : ℕ) (U V : Finset ℕ) (hv : V ⊆ P.filter (· < b))
        (heq : insert a U = insert b V) : a ≤ b := by
      have ha := mem_insert_self a U
      rw [heq] at ha
      rcases mem_insert.mp ha with rfl | ha
      · rfl
      · exact (mem_filter.mp (hv ha)).2.le
    have heq : p = q := le_antisymm (hmax _ _ _ _ hT he) (hmax _ _ _ _ hS he.symm)
    subst q
    have hpn : p ∉ S := fun hmem => (lt_irrefl p) (mem_filter.mp (hS hmem)).2
    have hqn : p ∉ T := fun hmem => (lt_irrefl p) (mem_filter.mp (hT hmem)).2
    have hST : S = T := by
      simpa only [erase_insert hpn, erase_insert hqn] using
        congrArg (fun U : Finset ℕ => U.erase p) he
    cases hST
    rfl
  · intro U hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    have hne : U.Nonempty := card_pos.mp (by omega)
    let p := U.max' hne
    have hp : p ∈ U := U.max'_mem _
    refine ⟨⟨p,U.erase p⟩, mem_sigma.mpr ⟨hsub hp, mem_powersetCard.mpr ⟨?_, ?_⟩⟩,
      insert_erase hp⟩
    · intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨hsub hq, lt_of_le_of_ne (U.le_max' q hq) hne⟩
    · rw [card_erase_of_mem hp, hcard]
      omega
  · intro ps _
    rfl

/-- Exact decomposition of the skeleton's actual average by the first prime
at every depth at least two, before separating the independent coordinates. -/
theorem averagedLayer_peel (side : TreeSide) (c B z d : ℝ) (j : ℕ) :
    averagedLayer side c B z (Real.exp d) (j+2) =
      ∑ p ∈ oddPrimes z, ∑ S ∈ ((oddPrimes z).filter (· < p)).powersetCard (j+1),
        tagMean c B z (fun t => if tested side 1 → 3*t p < d then
          boundaryTerm (otherSide side) ((oddPrimes z).filter (· < p)) S
            (Real.exp (d-t p)) t / p else 0) := by
  classical
  rw [averagedLayer, sum_by_largest]
  refine sum_congr rfl fun p _ => sum_congr rfl fun S hS => ?_
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hS
  apply congrArg (tagMean c B z)
  funext t
  exact boundaryTerm_insert_largest side _ S p t d (card_pos.mp (by omega))
    (fun q hq => (mem_filter.mp (hsub hq)).2)

end LegendreP2.Proofs.G10
