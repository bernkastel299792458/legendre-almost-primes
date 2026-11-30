import LegendreP2.Proofs.H25.WheelSquareMerged

/-! S9 §5. Divide a signed lcm certificate into independently checkable
boxes. For example, classify supported integers by their largest prime factor.
All terms with the same period then belong to the same box. -/
namespace LegendreP2.Proofs.H25

def bucketTerms (a : Array ℤ) (g prior : List ℕ) :=
  lcmProducts g g a ++ lcmProducts g prior a ++ lcmProducts prior g a

/-- Each step adds a new support block and checks all pairs involving it. -/
inductive LcmBuckets (a : Array ℤ) : List ℕ → ℕ → Prop where
  | empty : LcmBuckets a [] 0
  | step {prior : List ℕ} {total : ℕ} (g : List ℕ) (charge : ℕ)
      (previous : LcmBuckets a prior total)
      (check : lcmPriceTerms (bucketTerms a g prior) ≤ charge) :
      LcmBuckets a (g ++ prior) (total + charge)

private theorem box_left (E : ℕ → ℝ) (a : Array ℤ) (x y z : List ℕ) :
    lcmEvaluate E (lcmProducts (x++y) z a) =
      lcmEvaluate E (lcmProducts x z a) + lcmEvaluate E (lcmProducts y z a) := by
  simp only [lcmProducts,List.flatMap_append,lcmEvaluate_append]

private theorem box_right (E : ℕ → ℝ) (a : Array ℤ) (x y z : List ℕ) :
    lcmEvaluate E (lcmProducts x (y++z) a) =
      lcmEvaluate E (lcmProducts x y a) + lcmEvaluate E (lcmProducts x z a) := by
  induction x with
  | nil => simp [lcmProducts,lcmEvaluate]
  | cons i xs ih =>
    simp only [lcmProducts,List.flatMap_cons,List.map_append,lcmEvaluate_append] at *
    linarith

theorem LcmBuckets.bound {a : Array ℤ} {xs : List ℕ} {total : ℕ}
    (receipt : LcmBuckets a xs total) (E : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hE : ∀ m : ℕ, |E m| ≤ B*m) :
    |lcmEvaluate E (lcmProducts xs xs a)| ≤ B*total := by
  induction receipt with
  | empty => simp [lcmProducts,lcmEvaluate]
  | @step prior total g charge _ check ih =>
    have he : lcmEvaluate E (lcmProducts (g++prior) (g++prior) a) =
        lcmEvaluate E (bucketTerms a g prior) + lcmEvaluate E (lcmProducts prior prior a) := by
      rw [box_left,box_right,box_right]
      simp only [bucketTerms,lcmEvaluate_append]
      ring
    have hc : (lcmPriceTerms (bucketTerms a g prior):ℝ) ≤ charge := by exact_mod_cast check
    rw [he,Nat.cast_add,mul_add]
    calc
      _ ≤ |lcmEvaluate E (bucketTerms a g prior)| + |lcmEvaluate E (lcmProducts prior prior a)| :=
        abs_add_le _ _
      _ ≤ _ := by
        have sub := (lcmPriceTerms_sound (bucketTerms a g prior) E B hE).trans
          (mul_le_mul_of_nonneg_left hc hb)
        linarith

theorem lcmPrice_of_buckets {a : Array ℤ} {xs : List ℕ} {N R C M T : ℕ}
    (receipt : LcmBuckets a xs N)
    (same : squareRadix id (R.log2+1) xs = squareRadix id (R.log2+1) (supportList R C))
    (upper : N ≤ (M*T)^2) : LcmPrice R C T M a := by
  have perm : xs.Perm (supportList R C) := by
    apply (squareRadix_perm id (R.log2+1) xs).symm.trans
    rw [same]
    exact squareRadix_perm _ _ _
  intro E B hb hE
  have h : lcmEvaluate E (lcmProducts xs xs a) =
      lcmEvaluate E (lcmProducts (supportList R C) (supportList R C) a) := by
    simp only [lcmProducts_eval]
    calc
      _ = ((supportList R C).map fun i => (xs.map fun j =>
        (weightValue a i:ℝ)*(weightValue a j:ℝ)*E (i.lcm j)).sum).sum := (perm.map _).sum_eq
      _ = _ := by
        congr 1
        apply List.map_congr_left
        intro i _
        exact (perm.map _).sum_eq
  have hu : (N:ℝ) ≤ ((M:ℝ)*T)^2 := by exact_mod_cast upper
  rw [← h]
  exact (receipt.bound E B hb hE).trans (mul_le_mul_of_nonneg_left hu hb)

end LegendreP2.Proofs.H25