import S9High.FlexBins

namespace LegendreP2.Proofs.FlexTail
open S9Harmonic (FlexSlab)
open Finset

def chain (cap : ℕ) : ℕ → List FlexSlab → Bool
  | start, [] => decide (cap ≤ start)
  | start, s::ss => decide (s.lowN = start) && chain cap s.highN ss

/-- Add the bounds of adjacent harmonic bins, including empty terminal ranges. -/
theorem sum_slabs (ss : List FlexSlab) (start cap : ℕ) (covered : chain cap start ss = true)
    (A : Finset ℕ) (f : ℕ → ℝ) (X : ℝ) (cost : FlexSlab → ℝ)
    (lower : ∀ p ∈ A, start ≤ p) (upper : ∀ p ∈ A, p < cap)
    (each : ∀ s ∈ ss, ∀ B ⊆ A, (∀ p ∈ B, s.lowN ≤ p ∧ p < s.highN) →
      ∑ p ∈ B, f p ≤ X * cost s) :
    ∑ p ∈ A, f p ≤ X * (ss.map cost).sum := by
  classical
  induction ss generalizing start A with
  | nil =>
    have cut : cap ≤ start := of_decide_eq_true covered
    have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      (not_lt_of_ge (cut.trans (lower p hp))) (upper p hp)
    simp [empty]
  | cons s ss ih =>
    obtain ⟨eq,tail⟩ : s.lowN = start ∧ chain cap s.highN ss = true := by
      simpa only [chain,Bool.and_eq_true,decide_eq_true_eq] using covered
    let L := A.filter (· < s.highN)
    let H := A.filter (fun p => ¬ p < s.highN)
    have subL : L ⊆ A := Finset.filter_subset _ _
    have subH : H ⊆ A := Finset.filter_subset _ _
    have lc := each s List.mem_cons_self L subL (fun p hp =>
      ⟨eq ▸ lower p (subL hp),(Finset.mem_filter.mp hp).2⟩)
    have hc := ih s.highN tail H (fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => upper p (subH hp))
      (fun d hd B hb => each d (List.mem_cons_of_mem _ hd) B (Finset.Subset.trans hb subH))
    rw [← Finset.sum_filter_add_sum_filter_not A (· < s.highN)]
    exact (add_le_add lc hc).trans_eq (by simp [mul_add])

#print axioms sum_slabs
end LegendreP2.Proofs.FlexTail
