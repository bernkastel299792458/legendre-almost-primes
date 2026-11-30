import LegendreP2.Proofs.G27.SupportFee
import Mathlib.MeasureTheory.Integral.Average

/-! R1 audit_hybrid §§1–2 and S5 MAIN_S5. Select admissible deterministic
tags attaining at most the R23 mean, while retaining the cap of R25.
The boundedness and measurability lemmas follow G10/Layers. -/
noncomputable section
open Finset MeasureTheory
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G27

private theorem partialMean_measurable (c B : ℝ) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F)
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

private theorem partialMean_norm_le (c B : ℝ) {F : (ℕ → ℝ) → ℝ} {M : ℝ}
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

private def boundaryTerm (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) (t : ℕ → ℝ) : ℝ := by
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

private theorem boundaryTerm_measurable (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) :
    Measurable (boundaryTerm side P S Y) := by
  classical
  change Measurable (fun t => boundaryTerm side P S Y t)
  by_cases h : S.Nonempty
  · simp only [boundaryTerm, dif_pos h]
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_kept side S Y).compl.inter (measurableSet_kept side _ Y)
  · simpa [boundaryTerm, h] using (measurable_const : Measurable (fun _ : ℕ → ℝ => (0:ℝ)))

private theorem boundaryTerm_bounded (side : TreeSide) (P S : Finset ℕ) (Y : ℝ) :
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


private def chosenTag (c B : ℝ) (p : ℕ) (v : ℝ) : ℝ :=
  if (p:ℝ) < B then (c / oddEuler p) / (1-v/p) else Real.log p

private theorem chooseTags (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (hm : Measurable F)
    {M : ℝ} (hbound : ∀ t, ‖F t‖ ≤ M) (P : Finset ℕ) (G : ℕ → ℝ → Prop)
    (hdraw : ∀ p ∈ P, ∀ v ∈ Set.Ioc (0:ℝ) 1, G p (chosenTag c B p v))
    (ps : List ℕ) (t : ℕ → ℝ) (hsub : ∀ p ∈ ps, p ∈ P)
    (hinit : ∀ p ∈ P, p ∉ ps → G p (t p)) :
    ∃ u : ℕ → ℝ, (∀ p ∈ P, G p (u p)) ∧ F u ≤ averageTags c B F ps t := by
  induction ps generalizing t with
  | nil => exact ⟨t, fun p hp => hinit p hp (by simp), le_rfl⟩
  | cons p ps ih =>
    let next := fun v : ℝ => Function.update t p (chosenTag c B p v)
    have hrec (v : ℝ) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
        ∃ u, (∀ q ∈ P, G q (u q)) ∧ F u ≤ averageTags c B F ps (next v) := by
      apply ih (next v) (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
      intro q hq hnot
      by_cases he : q = p
      · subst q
        simpa [next] using hdraw p hq v hv
      · simpa [next, Function.update_of_ne he] using hinit q hq (by simp [he,hnot])
    by_cases hc : (p:ℝ) < B
    · let f := fun v : ℝ => averageTags c B F ps (next v)
      have hf : IntegrableOn f (Set.Ioc (0:ℝ) 1) := by
        apply Integrable.of_bound _ M (Filter.Eventually.of_forall fun v =>
          partialMean_norm_le c B hbound ps _)
        apply Measurable.aestronglyMeasurable
        dsimp only [f, next, chosenTag, if_pos hc]
        exact (partialMean_measurable c B hm ps).comp <|
          (measurable_update t (a := p)).comp (by fun_prop)
      obtain ⟨v,hv,hle⟩ := exists_le_setAverage (by simp : volume (Set.Ioc (0:ℝ) 1) ≠ 0)
        (by simp) hf
      obtain ⟨u, hu, hFu⟩ := hrec v hv
      refine ⟨u,hu,hFu.trans ?_⟩
      simpa [averageTags, hc, setAverage_eq, measureReal_def, f, next, chosenTag,
        intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hle
    · simpa [averageTags, hc, next, chosenTag] using hrec 1 ⟨zero_lt_one, le_rfl⟩

private theorem oddEuler_pos' (b : ℝ) : 0 < oddEuler b := by
  apply Finset.prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p from
    (mem_filter.mp hp).2.1.one_lt)
  exact sub_pos.mpr ((one_div_lt (zero_lt_one.trans h) zero_lt_one).mpr (by simpa using h))

/-- All the primes in the hybrid support receive admissible tags from the very
same draw that minimizes the loss. The result applies to both tree sides. -/
theorem hybridBoundaryWitness (rs : RosserAPI) (side : TreeSide) (b Y : ℝ) (hb : 463181 < b)
    (hY : 100 ≤ Y) (hsqrt : side = .lower → b ≤ Real.sqrt Y) :
    ∃ tags : ℕ → ℝ, ModulusCap side tags b Y (0.10331*Y) ∧
      boundaryMass side (oddPrimes b) tags Y ≤
        tagMean hybridC 463181 b (fun t => boundaryMass side (oddPrimes b) t Y) := by
  classical
  let P := oddPrimes b
  let G := fun (p : ℕ) (v : ℝ) => Real.log p ≤ v ∧
    (p ≤ 7 → (1.12288:ℝ)/oddEuler p ≤ v)
  let F := fun t => boundaryMass side P t Y
  have hF : Measurable F := by
    change Measurable (fun t => ∑ S ∈ P.powerset, boundaryTerm side P S Y t)
    exact Finset.measurable_fun_sum _ fun S _ => boundaryTerm_measurable side P S Y
  choose C hC using (fun S : Finset ℕ => boundaryTerm_bounded side P S Y)
  have hM : ∀ t, ‖F t‖ ≤ ∑ S ∈ P.powerset, C S := by
    intro t
    change ‖∑ S ∈ P.powerset, boundaryTerm side P S Y t‖ ≤ _
    exact (norm_sum_le ..).trans (sum_le_sum fun S _ => hC S t)
  have hdraw : ∀ p ∈ P, ∀ v ∈ Set.Ioc (0:ℝ) 1, G p (chosenTag hybridC 463181 p v) := by
    intro p hp v hv
    obtain ⟨_,hpr,_⟩ := mem_filter.mp hp
    have h1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp0 : (0:ℝ) < p := zero_lt_one.trans h1
    by_cases hc : (p:ℝ) < 463181
    · have hmember : p ∈ oddPrimes 463181 := mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_ceil.mpr hc), (mem_filter.mp hp).2⟩
      have hbase : 0 ≤ hybridC / oddEuler p := div_nonneg (by linarith [rs.record.1]) (oddEuler_pos' _).le
      have hden : 0 < 1 - v/p := sub_pos.mpr ((div_lt_one hp0).mpr (hv.2.trans_lt h1))
      have htag := le_div_self hbase hden (sub_le_self _ (div_nonneg hv.1.le hp0.le))
      unfold chosenTag
      rw [if_pos hc]
      exact ⟨(rs.record.2 p hmember).trans htag, fun _ =>
        (div_le_div_of_nonneg_right rs.record.1 (oddEuler_pos' _).le).trans htag⟩
    · simp only [chosenTag, hc, if_false]
      refine ⟨le_rfl, fun h => False.elim (hc ?_)⟩
      exact_mod_cast (show p < 463181 by omega)
  obtain ⟨t, ht, htle⟩ := chooseTags hybridC 463181 F hF hM P G hdraw
    (P.sort (· ≤ ·)) (fun p => Real.log p) (by simp)
    (by intro p hp h; exact (h (by simpa using hp)).elim)
  exact ⟨t, modulusCap_of_support rs.support side t b Y hY hsqrt
    (fun p hp => (ht p hp).1) (fun p hp => (ht p hp).2), htle⟩

/-- R23 supplies a simultaneous cap and an absolute first-failure allowance
for one fixed deterministic Rosser tree. -/
theorem hybridLossWitness (pe : LegendreInputs.PrimeEstimates) (rs : RosserAPI)
    (side : TreeSide) (b Y : ℝ) (hb : 463181 < b) (hY : 100 ≤ Y)
    (hroot : side = .lower → b ≤ Real.sqrt Y)
    (hs : (if side = .upper then 1 else 2 : ℝ) ≤ Real.log Y / Real.log b) :
    ∃ tags : ℕ → ℝ, ModulusCap side tags b Y (0.10331*Y) ∧
      boundaryMass side (oddPrimes b) tags Y ≤ oddEuler b *
        layerSum side (100027/100000) (Real.log Y / Real.log b) (oddPrimes b).card := by
  obtain ⟨t, hcap, havg⟩ := hybridBoundaryWitness rs side b Y hb hY hroot
  refine ⟨t,hcap,havg.trans ?_⟩
  have top : tagTop hybridC 463181 b = Real.log b := if_neg hb.not_ge
  have h := rs.averaged side hybridC 463181 b Y (100027/100000)
    (by linarith [rs.record.1]) (by norm_num) (by linarith) (by norm_num)
    (fun _ => rfl) (by simpa [min_eq_left hb.le] using rs.record.2)
    (by simpa [hb.not_ge] using rs.mixed pe.dim (tagTop hybridC 463181 b))
    (by simpa [top] using hs)
  simpa only [top] using h

end LegendreP2.Proofs.G27
