import LegendreP2.Skeleton.BandsTasks

/-! Compose closed real log-window estimates with independently chosen
certificates on the subintervals, including a finite bridge to a ray. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton

def coversSlabs {α : Type*} (left right : α → ℚ) (lo hi : ℚ) : List α → Bool
  | [] => false
  | a :: rest => decide (left a ≤ lo) &&
      (decide (hi ≤ right a) || coversSlabs left right (right a) hi rest)

theorem coversSlabs_sound {α : Type*} (left right : α → ℚ) (lo hi : ℚ)
    (tiles : List α) (checked : coversSlabs left right lo hi tiles = true)
    (x : ℝ) (lower : (lo:ℝ) ≤ x) (upper : x ≤ (hi:ℝ)) :
    ∃ a ∈ tiles, (left a:ℝ) ≤ x ∧ x ≤ (right a:ℝ) := by
  induction tiles generalizing lo with
  | nil => simp [coversSlabs] at checked
  | cons a rest ih =>
    change (decide (left a ≤ lo) &&
      (decide (hi ≤ right a) || coversSlabs left right (right a) hi rest)) = true at checked
    obtain ⟨start,continue_⟩ := Bool.and_eq_true_iff.mp checked
    have start' : (left a:ℝ) ≤ (lo:ℝ) := Rat.cast_le.mpr (of_decide_eq_true start)
    by_cases within : x ≤ (right a:ℝ)
    · exact ⟨a, List.mem_cons_self, start'.trans lower, within⟩
    · have later : ¬ hi ≤ right a := fun h => within (upper.trans (Rat.cast_le.mpr h))
      have next : coversSlabs left right (right a) hi rest = true := by simpa [later] using continue_
      obtain ⟨b,mem,low,high⟩ := ih (right a) next (le_of_not_ge within)
      exact ⟨b, List.mem_cons_of_mem _ mem, low, high⟩

def PaidSlabs {α : Type*} (r : BandRow) (F : ℕ → Prop)
    (left right : α → ℚ) (tiles : List α) : Prop :=
  ∀ a ∈ tiles, OnRow r fun n => (left a:ℝ) ≤ logX n → logX n ≤ (right a:ℝ) → F n

theorem boundedRowOfSlabs {α : Type*} (r : BandRow) (F : ℕ → Prop)
    (left right : α → ℚ) (tiles : List α) (hi : ℚ) (top : r.hi = some hi)
    (checked : coversSlabs left right r.lo hi tiles = true)
    (paid : PaidSlabs r F left right tiles) : OnRow r F := by
  intro n hn hc
  obtain ⟨a,mem,low,high⟩ := coversSlabs_sound left right r.lo hi tiles checked (logX n)
    hc.1 (hc.2 hi (by simp [top]))
  exact paid a mem n hn hc low high

theorem rowOfSlabsAndRay {α : Type*} (r : BandRow) (F : ℕ → Prop)
    (left right : α → ℚ) (tiles : List α) (cut : ℚ)
    (checked : coversSlabs left right r.lo cut tiles = true)
    (paid : PaidSlabs r F left right tiles)
    (tail : OnRow r fun n => (cut:ℝ) ≤ logX n → F n) : OnRow r F := by
  intro n hn hc
  by_cases finite : logX n ≤ (cut:ℝ)
  · obtain ⟨a,mem,low,high⟩ := coversSlabs_sound left right r.lo cut tiles checked (logX n) hc.1 finite
    exact paid a mem n hn hc low high
  · exact tail n hn hc (le_of_not_ge finite)

#print axioms coversSlabs_sound
#print axioms boundedRowOfSlabs
#print axioms rowOfSlabsAndRay
end LegendreP2.Proofs.H28
