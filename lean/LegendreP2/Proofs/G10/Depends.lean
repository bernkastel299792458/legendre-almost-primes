import LegendreP2.Proofs.G10.Layers

/-! R23, R1 audit_hybrid §2. Fubini for the finite family of random tags:
a largest coordinate can be averaged first and irrelevant coordinates removed. -/
noncomputable section
open Finset MeasureTheory
open LegendreP2.Skeleton
namespace LegendreP2.Proofs.G10

def drawTag (c B : ℝ) (p : ℕ) (v : ℝ) : ℝ :=
  if (p : ℝ) < B then (c / oddEuler p) / (1-v/p) else Real.log p

theorem drawTag_measurable (c B : ℝ) (p : ℕ) : Measurable (drawTag c B p) := by
  unfold drawTag
  split <;> fun_prop

theorem averageTags_cons_integral (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (p : ℕ)
    (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B F (p :: ps) t =
      ∫ v in (0 : ℝ)..1, averageTags c B F ps (Function.update t p (drawTag c B p v)) := by
  by_cases h : (p : ℝ) < B <;> simp [averageTags, drawTag, h]

private theorem unit_square_swap (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (M : ℝ) (hb : ∀ v w, ‖F v w‖ ≤ M) :
    (∫ v in (0:ℝ)..1, ∫ w in (0:ℝ)..1, F v w) =
      ∫ w in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F v w := by
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  apply integral_integral_swap
  exact Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ (fun x => hb x.1 x.2))

/-- The skeleton's successive unit-interval integrals commute, including
when one of the two primes carries its deterministic logarithm. -/
theorem averageTags_swap (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (hF : Measurable F)
    (M : ℝ) (hb : ∀ t, ‖F t‖ ≤ M) (p q : ℕ) (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B F (p :: q :: ps) t = averageTags c B F (q :: p :: ps) t := by
  by_cases hpq : p = q
  · subst q
    rfl
  let G := fun v w => averageTags c B F ps
    (Function.update (Function.update t p (drawTag c B p v)) q (drawTag c B q w))
  have hm : Measurable (Function.uncurry G) := by
    apply (averageTags_measurable c B hF ps).comp
    exact (measurable_update' (a := q)).comp
      (((measurable_update t).comp ((drawTag_measurable c B p).comp measurable_fst)).prodMk
        ((drawTag_measurable c B q).comp measurable_snd))
  simp_rw [averageTags_cons_integral]
  calc
    _ = ∫ w in (0:ℝ)..1, ∫ v in (0:ℝ)..1, G v w :=
      unit_square_swap G hm M (fun _ _ => averageTags_norm_le c B hb ps _)
    _ = _ := by simp only [G, Function.update_comm hpq]

theorem averageTags_perm (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (hF : Measurable F)
    (M : ℝ) (hb : ∀ t, ‖F t‖ ≤ M) {ps qs : List ℕ} (h : ps.Perm qs) (t : ℕ → ℝ) :
    averageTags c B F ps t = averageTags c B F qs t := by
  induction h generalizing t with
  | nil => rfl
  | cons p h ih => simp_rw [averageTags_cons_integral, ih]
  | swap => exact averageTags_swap c B F hF M hb _ _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ t).trans (ih₂ t)

def dependsOn (Q : Finset ℕ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ t u, (∀ q ∈ Q, t q = u q) → F t = F u

theorem averageTags_dependsOn (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (Q : Finset ℕ)
    (h : dependsOn Q F) (ps : List ℕ) : dependsOn Q (averageTags c B F ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    intro t u htu
    rw [averageTags_cons_integral, averageTags_cons_integral]
    apply intervalIntegral.integral_congr
    intro v _
    apply ih
    intro q hq
    by_cases he : q = p <;> simp [he, htu q hq, Function.update_of_ne]

theorem averageTags_filter (c B : ℝ) (F : (ℕ → ℝ) → ℝ) (Q : Finset ℕ)
    (hF : dependsOn Q F) (ps : List ℕ) (t : ℕ → ℝ) :
    averageTags c B F ps t = averageTags c B F (ps.filter (· ∈ Q)) t := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : p ∈ Q
    · simp only [List.filter_cons, decide_eq_true hp, if_true]
      simp_rw [averageTags_cons_integral, ih]
    · simp only [List.filter_cons, decide_eq_false hp, if_false, averageTags_cons_integral]
      have h v : averageTags c B F ps (Function.update t p (drawTag c B p v)) =
          averageTags c B F ps t := by
        apply averageTags_dependsOn c B F Q hF ps
        intro q hq
        have hqp : q ≠ p := fun e => hp (e ▸ hq)
        exact Function.update_of_ne hqp _ _
      simp [h, ih]

private theorem averageTags_hold (c B : ℝ) (G : ℝ → (ℕ → ℝ) → ℝ)
    (p : ℕ) (ps : List ℕ) (hn : p ∉ ps) (t : ℕ → ℝ) :
    averageTags c B (fun x => G (x p) x) ps t = averageTags c B (G (t p)) ps t := by
  induction ps generalizing t with
  | nil => rfl
  | cons q qs ih =>
    have hpq : p ≠ q := fun e => hn (List.mem_cons.mpr (Or.inl e))
    have htail : p ∉ qs := fun h => hn (List.mem_cons_of_mem q h)
    rw [averageTags_cons_integral, averageTags_cons_integral]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [ih htail, Function.update_of_ne hpq]

private theorem mem_odd {p : ℕ} {z : ℝ} :
    p ∈ oddPrimes z ↔ (p : ℝ) < z ∧ p.Prime ∧ 2 < p := by
  simp [oddPrimes, Nat.lt_ceil]

/-- Integrate the largest prime on the outside. Each child function only
uses the smaller primes and their original independent tag laws. -/
theorem tagMean_largest (c B z : ℝ) (p : ℕ) (hp : p ∈ oddPrimes z)
    (G : ℝ → (ℕ → ℝ) → ℝ) (hm : Measurable (fun x : ℕ → ℝ => G (x p) x))
    (M : ℝ) (hb : ∀ x : ℕ → ℝ, ‖G (x p) x‖ ≤ M)
    (hG : ∀ a, dependsOn (oddPrimes p) (G a)) :
    tagMean c B z (fun x => G (x p) x) =
      ∫ v in (0:ℝ)..1, tagMean c B p (G (drawTag c B p v)) := by
  let Q := insert p (oddPrimes p)
  let F := fun x : ℕ → ℝ => G (x p) x
  have hf : dependsOn Q F := by
    intro t u htu
    dsimp [F]
    rw [htu p (mem_insert_self _ _)]
    exact hG _ _ _ (fun q hq => htu q (mem_insert_of_mem hq))
  have hn : p ∉ oddPrimes (p:ℝ) := fun h => lt_irrefl _ (mem_odd.mp h).1
  have hsub : oddPrimes (p:ℝ) ⊆ oddPrimes z := by
    intro q hq
    obtain ⟨hqp,hq'⟩ := mem_odd.mp hq
    exact mem_odd.mpr ⟨hqp.trans (mem_odd.mp hp).1, hq'⟩
  let ps := (oddPrimes z).sort (· ≤ ·)
  let qs := (oddPrimes (p:ℝ)).sort (· ≤ ·)
  have hnp : p ∉ qs := by simpa [qs] using hn
  have hperm : (ps.filter (· ∈ Q)).Perm (p :: qs) := by
    apply (List.perm_ext_iff_of_nodup ((sort_nodup _ _).filter _) (List.nodup_cons.mpr
      ⟨hnp, sort_nodup _ _⟩)).mpr
    intro q
    simp only [ps, qs, List.mem_filter, mem_sort, decide_eq_true_eq, List.mem_cons,
      Q, mem_insert]
    exact ⟨And.right, fun h => ⟨h.elim (fun e => e ▸ hp) (fun hq => hsub hq), h⟩⟩
  let t : ℕ → ℝ := fun q => Real.log q
  change averageTags c B F ps t = _
  rw [averageTags_filter c B F Q hf, averageTags_perm c B F hm M hb hperm,
    averageTags_cons_integral]
  apply intervalIntegral.integral_congr
  intro v _
  change averageTags c B (fun x => G (x p) x) qs (Function.update t p (drawTag c B p v)) = _
  rw [averageTags_hold c B G p qs hnp, Function.update_self]
  apply averageTags_dependsOn c B _ _ (hG _) qs
  intro q hq
  have hqp : q ≠ p := fun e => hn (e ▸ hq)
  exact Function.update_of_ne hqp _ _

end LegendreP2.Proofs.G10
