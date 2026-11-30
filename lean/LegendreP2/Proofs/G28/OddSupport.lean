import LegendreP2.Proofs.G28.OddBlock

/-! S5 MAIN_S5 and S7 PRIME. The averaged odd coefficient still has the
strict support 0.10331 Y. Small-prime labels acquire their lower bounds
when their own integration coordinate is processed. -/
namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

private def admissibleTag (p : ℕ) (v : ℝ) : Prop :=
  Real.log p ≤ v ∧ (p ≤ 7 → 1.12288 / oddEuler p ≤ v)

private theorem mean_zero (rs : RosserAPI) (z : ℝ) (F : (ℕ → ℝ) → ℝ)
    (vanish : ∀ t, (∀ p ∈ oddPrimes z, admissibleTag p (t p)) → F t = 0) :
    tagMean hybridC 463181 z F = 0 := by
  let P := oddPrimes z
  have aux (ps : List ℕ) (t : ℕ → ℝ) (sub : ∀ p ∈ ps, p ∈ P)
      (already : ∀ p ∈ P, p ∉ ps → admissibleTag p (t p)) :
      averageTags hybridC 463181 F ps t = 0 := by
    induction ps generalizing t with
    | nil => exact vanish t (fun p hp => already p hp (by simp))
    | cons p ps ih =>
      have mem := sub p (by simp)
      have hp := (mem_filter.mp mem).2
      have hp2 : (2:ℝ) < p := by exact_mod_cast hp.2
      have rest : ∀ a ∈ ps, a ∈ P := fun a ha => sub a (List.mem_cons_of_mem _ ha)
      have update (v : ℝ) (hv : admissibleTag p v) :
          ∀ a ∈ P, a ∉ ps → admissibleTag a ((Function.update t p v) a) := by
        intro a ha htail
        by_cases eq : a = p
        · simpa [eq] using hv
        · simpa [Function.update_of_ne eq] using already a ha (by simp [eq, htail])
      by_cases small : (p:ℝ) < 463181
      · simp only [averageTags, if_pos small]
        refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) ?_).trans (by simp)
        intro v hv
        rw [Set.uIcc_of_le zero_le_one] at hv
        have record := rs.record.2 p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr small), hp⟩)
        have hden : 0 < 1-v/p := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith [hv.2]))
        have inv : hybridC / oddEuler p ≤ (hybridC / oddEuler p)/(1-v/p) :=
          (le_div_iff₀ hden).mpr (mul_le_of_le_one_right
            ((Real.log_nonneg (by linarith)).trans record)
            (sub_le_self _ (div_nonneg hv.1 (by linarith))))
        have epos : 0 ≤ oddEuler p := prod_nonneg fun a ha => by
          have ha2 : (2:ℝ) < a := by exact_mod_cast (mem_filter.mp ha).2.2
          exact sub_nonneg.mpr ((div_le_one₀ (by linarith)).mpr (by linarith))
        exact ih _ rest (update _ ⟨record.trans inv, fun _ =>
          (div_le_div_of_nonneg_right rs.record.1 epos).trans inv⟩)
      · simp only [averageTags, if_neg small]
        exact ih _ rest (update _ ⟨le_rfl, fun h => (small (by exact_mod_cast
          (show p < 463181 by omega))).elim⟩)
  apply aux
  · simpa [P]
  · intro p hp hn
    exact (hn (by simpa [P] using hp)).elim

theorem oddAxis_support (rs : RosserAPI) (z Y : ℝ) (hY : 100 ≤ Y) (d : ℕ)
    (hd : d ∈ oddModuli z) (large : 0.10331 * Y ≤ d) : oddAxisCoeff 463181 z Y d = 0 := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
  have hf : (∏ p ∈ S, p).primeFactors = S :=
    Nat.primeFactors_prod (fun p hp => (mem_filter.mp (mem_powerset.mp hS hp)).2.1)
  unfold oddAxisCoeff oddMeanCoeff
  rw [hf]
  apply mean_zero rs
  intro t ht
  have notKept : ¬ kept .upper t Y S := by
    intro hk
    have bound := rs.support .upper z Y S t hY (by intro h; cases h) (mem_powerset.mp hS)
      (fun p hp => (ht p (mem_powerset.mp hS hp)).1)
      (fun p hp => (ht p (mem_powerset.mp hS hp)).2) hk
    exact bound.not_ge (by simpa only [Nat.cast_prod] using large)
  simp only [subsetCoeff, if_neg notKept]

end
end LegendreP2.Proofs.G28
