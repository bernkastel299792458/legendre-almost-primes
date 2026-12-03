import Wheel.PeriodicQuotients

namespace LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedBounds
open LegendreP2.Skeleton FutureWheel37Sieve FutureWheel37Scaled

def entry (raw : ℕ → ℕ) (upper : Packed) (j : ℕ) : Bool :=
  let v := upper.read j
  v == 0 || decide (raw j + 1 ≤ v)

/-- Transfer a bound at a wider interval to every shorter interval with the same quoted price. -/
def lookup (raw : ℕ → ℕ) (move upper : Packed) (j : ℕ) : ℕ :=
  let v := upper.read (j + move.read j)
  if v = 0 then raw j else v - 1

theorem valid {W u : ℕ} {raw : ℕ → ℕ} (physical : ∀ j s, wheelCount W s (u*j) ≤ raw j)
    (move upper : Packed) (stored : Between (entry raw upper) 0 upper.size) :
    ∀ j s, wheelCount W s (u*j) ≤ lookup raw move upper j := by
  intro j s
  let k := j + move.read j
  change _ ≤ if upper.read k = 0 then raw j else upper.read k - 1
  split
  · exact physical j s
  · rename_i nz
    have hk : k < upper.size := by
      by_contra! h
      exact nz (by simp [Packed.read,not_lt.mpr h])
    have e := stored k (Nat.zero_le _) hk
    have q : raw k + 1 ≤ upper.read k := by simpa [entry,nz] using e
    have widths : u*j ≤ u*k := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have inc : wheelCount W s (u*j) ≤ wheelCount W s (u*k) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono widths))
    exact inc.trans ((physical k s).trans (by omega))

theorem rawBound {u W : ℕ} {first rest : List Charge}
    (initial : Sound u 2310 W19 first) (later : Sound u W19 W rest) (j s : ℕ) :
    wheelCount W s (u*j) ≤ price rest j (after u first j) :=
  later j _ (after_bound initial j) s

theorem priceTable (p : PrimeTail) (u : ℕ) {f : ℕ → ℕ}
    (bounded : ∀ j s, wheelCount p.wheel.period s (u*j) ≤ f j)
    (b : ℕ) (quotes : List (ℕ×ℕ)) (h : check f b quotes=true) :
    p.wheel.CapTable (absTableU u b quotes) := by
  apply claims_abs_u
  induction quotes generalizing b with
  | nil => trivial
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨fun s=>(bounded b s).trans h.1, ih _ h.2⟩

#print axioms valid
#print axioms priceTable
end LegendreP2.Proofs.H25.WheelTables.QuotientTable.SharedBounds
