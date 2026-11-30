import LegendreP2.Skeleton.SieveRosser
import LegendreP2.Rosser.Basic

/-! R23, R1 audit_hybrid §§1–2 and V2 §§2–3. Split the actual iterated
average of the first-failure mass by depth. Each Boolean prefix test is
measurable; its contribution has a uniform bound independent of the tags. -/

noncomputable section
open Finset MeasureTheory
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

theorem averageTags_measurable (c B : ℝ) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F)
    (ps : List ℕ) : Measurable (averageTags c B F ps) := by
  induction ps with
  | nil => exact hF
  | cons p ps ih =>
    by_cases h : (p : ℝ) < B
    · simp only [averageTags, h, if_true,
        intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
      apply StronglyMeasurable.measurable
      apply StronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun q : (ℕ → ℝ) × ℝ =>
          averageTags c B F ps (Function.update q.1 p ((c / oddEuler p) / (1-q.2/p))))
      apply Measurable.stronglyMeasurable
      have hu := (measurable_update' (X := fun _ : ℕ => ℝ) (a := p)).comp
        (measurable_fst.prodMk (show Measurable (fun q : (ℕ → ℝ) × ℝ =>
          (c / oddEuler p) / (1-q.2/p)) by fun_prop))
      simpa only [Function.comp_def] using ih.comp hu
    · simpa only [averageTags, h, if_false, Function.comp_def] using
        ih.comp (measurable_update_left (X := fun _ : ℕ => ℝ) (a := p) (x := Real.log p))

theorem averageTags_norm_le (c B : ℝ) {F : (ℕ → ℝ) → ℝ} {M : ℝ}
    (hF : ∀ t, ‖F t‖ ≤ M) (ps : List ℕ) (t : ℕ → ℝ) :
    ‖averageTags c B F ps t‖ ≤ M := by
  induction ps generalizing t with
  | nil => exact hF t
  | cons p ps ih =>
    by_cases h : (p : ℝ) < B
    · simp only [averageTags, h, if_true]
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := 1) (C := M) fun v _ =>
          ih (Function.update t p ((c / oddEuler p) / (1-v/p))))
    · simpa [averageTags, h] using ih (Function.update t p (Real.log p))

/-- Linearity of the skeleton's finite iterated integral on bounded measurable summands. -/
theorem averageTags_sum {ι : Type*} (I : Finset ι) (c B : ℝ)
    (F : ι → (ℕ → ℝ) → ℝ) (hm : ∀ i ∈ I, Measurable (F i))
    (hb : ∀ i ∈ I, ∃ M : ℝ, ∀ t, ‖F i t‖ ≤ M) (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B (fun x => ∑ i ∈ I, F i x) ps t =
      ∑ i ∈ I, averageTags c B (F i) ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : (p : ℝ) < B
    · simp only [averageTags, h, if_true, ih]
      apply intervalIntegral.integral_finsetSum
      intro i hi
      obtain ⟨M, hM⟩ := hb i hi
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1)).2
      refine Integrable.of_bound ?_ M (Filter.Eventually.of_forall fun v =>
        averageTags_norm_le c B hM ps _)
      apply Measurable.aestronglyMeasurable
      have hu := (measurable_update t (a := p)).comp (show Measurable (fun v : ℝ =>
        (c / oddEuler p) / (1-v/p)) by fun_prop)
      simpa only [Function.comp_def] using (averageTags_measurable c B (hm i hi) ps).comp hu
    · simp only [averageTags, h, if_false, ih]

@[simp] theorem averageTags_const (c B k : ℝ) (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B (fun _ => k) ps t = k := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => by_cases h : (p:ℝ) < B <;> simp [averageTags, h, ih]

/-- A contribution depending on one coordinate integrates exactly once. -/
theorem averageTags_eval (c B : ℝ) (p : ℕ) (f : ℝ → ℝ)
    (ps : List ℕ) (hn : ps.Nodup) (t : ℕ → ℝ) :
    averageTags c B (fun x => f (x p)) ps t =
      if p ∈ ps then
        if (p:ℝ) < B then ∫ v in (0:ℝ)..1, f ((c / oddEuler p) / (1-v/p))
        else f (Real.log p)
      else f (t p) := by
  induction ps generalizing t with
  | nil => simp [averageTags]
  | cons q qs ih =>
    obtain ⟨hnew, hnodup⟩ := List.nodup_cons.mp hn
    by_cases he : p = q
    · subst q
      by_cases h : (p:ℝ) < B <;> simp [averageTags, h, ih hnodup, hnew]
    · by_cases h : (q:ℝ) < B <;> by_cases hm : p ∈ qs <;>
        simp [averageTags, h, ih hnodup, he, hm, Function.update_of_ne]

def boundaryTerm (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) (t : ℕ → ℝ) : ℝ := by
  classical
  exact if h : S.Nonempty then
    let p := S.min' h
    if ¬ kept side t Y S ∧ kept side t Y (S.erase p)
    then (∏ q ∈ P.filter (· < p), (1-1/(q : ℝ))) / (∏ q ∈ S, (q : ℝ))
    else 0 else 0

private theorem measurableSet_kept (side : TreeSide) (S : Finset ℕ) (Y : ℝ) :
    MeasurableSet {t | kept side t Y S} := by
  classical
  unfold kept
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro p
  apply MeasurableSet.iInter
  intro hp
  apply MeasurableSet.iInter
  intro htest
  apply measurableSet_lt _ measurable_const
  fun_prop

theorem boundaryTerm_measurable (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) :
    Measurable (boundaryTerm side P S Y) := by
  classical
  change Measurable (fun t => boundaryTerm side P S Y t)
  by_cases h : S.Nonempty
  · simp only [boundaryTerm, dif_pos h]
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_kept side S Y).compl.inter (measurableSet_kept side _ Y)
  · simpa [boundaryTerm, h] using (measurable_const : Measurable (fun _ : ℕ → ℝ => (0:ℝ)))

theorem boundaryTerm_bounded (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) :
    ∃ M : ℝ, ∀ t, ‖boundaryTerm side P S Y t‖ ≤ M := by
  classical
  by_cases h : S.Nonempty
  · refine ⟨‖(∏ q ∈ P.filter (· < S.min' h), (1-1/(q : ℝ))) / (∏ q ∈ S, (q : ℝ))‖, ?_⟩
    intro t
    simp only [boundaryTerm, dif_pos h]
    split
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg _
  · exact ⟨0, by simp [boundaryTerm, h]⟩

def averagedLayer (side : TreeSide) (c B z Y : ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (oddPrimes z).powersetCard j, tagMean c B z (boundaryTerm side (oddPrimes z) S Y)

theorem tagMean_boundaryMass_eq_sum (side : TreeSide) (c B z Y : ℝ) :
    tagMean c B z (fun t => boundaryMass side (oddPrimes z) t Y) =
      ∑ j ∈ range ((oddPrimes z).card + 1), averagedLayer side c B z Y j := by
  let P := oddPrimes z
  change averageTags c B (fun t => ∑ S ∈ P.powerset, boundaryTerm side P S Y t) _ _ = _
  rw [averageTags_sum _ _ _ _ (fun S _ => boundaryTerm_measurable side P S Y)
    (fun S _ => boundaryTerm_bounded side P S Y)]
  exact sum_powerset P _

private def upperFlag (side : TreeSide) := decide (side = .upper)

private theorem kept_iff_supported (side : TreeSide) (S : Finset ℕ) (Y : ℝ) (t : ℕ → ℝ) :
    kept side t Y S ↔ Rosser.supported (upperFlag side) t (Real.log Y) S := by
  cases side <;> simp [kept, Rosser.supported, upperFlag, tested, Rosser.checked,
    Rosser.above, Nat.even_iff, Nat.odd_iff]

theorem averagedLayer_wrong_parity (side : TreeSide) (c B z Y : ℝ) (j : ℕ)
    (hj : j % 2 ≠ (if side = .lower then 0 else 1)) :
    averagedLayer side c B z Y j = 0 := by
  classical
  apply sum_eq_zero
  intro S hS
  have hc := (mem_powersetCard.mp hS).2
  have hz : boundaryTerm side (oddPrimes z) S Y = fun _ => 0 := by
    funext t
    unfold boundaryTerm
    split <;> rename_i h
    · dsimp only
      split <;> rename_i hf
      · exfalso
        have hb : Rosser.boundary (upperFlag side) t (Real.log Y) S :=
          ⟨_, S.min'_mem h, fun p hp => S.min'_le p hp,
            (kept_iff_supported ..).mp hf.2, fun hs => hf.1 ((kept_iff_supported ..).mpr hs)⟩
        have hp := Rosser.boundary_parity hb
        cases side <;> simp_all [Rosser.checked, upperFlag]
      · rfl
    · rfl
  rw [hz]
  exact averageTags_const .. 

@[simp] theorem averagedLayer_zero (side : TreeSide) (c B z Y : ℝ) :
    averagedLayer side c B z Y 0 = 0 := by
  have h : boundaryTerm side (oddPrimes z) ∅ Y = fun _ => 0 := by
    funext t
    simp [boundaryTerm]
  simp [averagedLayer, h, tagMean]

end LegendreP2.Proofs.G10
