import LegendreP2.Assembly.Low
import LegendreP2.Proofs.H25.Row24
import LegendreP2.Proofs.H25.Row25
import LegendreP2.Proofs.H25.Row26
import LegendreP2.Proofs.H25.Row27
import LegendreP2.Proofs.H25.Row28
import LegendreP2.Proofs.H25.Row29
import LegendreP2.Proofs.H25.Row30
import LegendreP2.Proofs.H25.Row31
import LegendreP2.Proofs.H25.Row32
import LegendreP2.Proofs.H25.Row33
import LegendreP2.Proofs.H25.Row34
import LegendreP2.Proofs.H25.Row35
import LegendreP2.Proofs.H25.Row36
import LegendreP2.Proofs.H25.Row37
import LegendreP2.Proofs.H25.Refined2310Row38
import LegendreP2.Proofs.K4.Row37K4
import LegendreP2.Finite2.Range66
import LegendreP2.Finite2.LogBounds
import LegendreP2.Proofs.Q2.S9Positive

/-! Q1 · Finite prefix up to L = 66 (F2b `Finite2`) and S9 from row index 23 = `[66,70]`.

* `finite66`, `seam66`: F2b's `seam_range_66` and `log_lower_66`, restated for the
  assembly (`Good`, `logX`, left endpoint of frozen row 23).
* `s9PaidIndices i`: the frozen outer cells of row `i` already paid in Lean —
  H25's registered batch for that row (`s9Batch i`, the same batches as
  `H25.checkedRows i` on rows 23–37; rows below the seam are not imported),
  plus, on row 36 (`[122,125]`, one-based row 37), the 653 cells of K2–K4
  (`K4.Row37K4.allSlots`).
* `s9Unpaid i`: the complementary list — every in-range cell index of row `i` not in
  `s9PaidIndices i`. These are exactly the cells the field `S9Neg.cells` asks for.
* `s9Receipts`: `Assembly.LowReceipts 23` (receipt route, `s9FromReceipts`): the
  hybrid grants of rows 31–37 come from Q2 (`Q2.s9LowReceiptsHybrid`), the negative
  receipts of rows 23–37 from H25's `rowReceipt_of_partition`. -/

namespace LegendreP2.Final

open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

/-! ### Seam at 66 -/

theorem frozenRow23_lo : (frozenRow 23).band.lo = 66 := rfl

theorem finite66 (n : ℕ) (hn : 1 ≤ n) (hs : n < 214643579785917) : Good n :=
  Finite2.seam_range_66 n hn hs

theorem seam66 (n : ℕ) (hn : 214643579785917 ≤ n) :
    ((frozenRow 23).band.lo : ℝ) ≤ logX n := by
  rw [frozenRow23_lo]
  exact (by norm_num : ((66 : ℚ) : ℝ) = 66).le.trans (Finite2.log_lower_66 n hn)

/-! ### Paid S9 cells -/

/-- H25's registered batch on each row from the seam on (as in `H25.checkedRows`). -/
def s9Batch (i : Fin 38) : H25.PaidBatch i :=
  match i with
  | ⟨37, _⟩ => H25.Refined2310Row38.known
  | ⟨36, _⟩ => H25.Row37.known
  | ⟨35, _⟩ => H25.Row36.known
  | ⟨34, _⟩ => H25.Row35.known
  | ⟨33, _⟩ => H25.Row34.known
  | ⟨32, _⟩ => H25.Row33.known
  | ⟨31, _⟩ => H25.Row32.known
  | ⟨30, _⟩ => H25.Row31.known
  | ⟨29, _⟩ => H25.Row30.known
  | ⟨28, _⟩ => H25.Row29.known
  | ⟨27, _⟩ => H25.Row28.known
  | ⟨26, _⟩ => H25.Row27.known
  | ⟨25, _⟩ => H25.Row26.known
  | ⟨24, _⟩ => H25.Row25.known
  | ⟨23, _⟩ => H25.Row24.known
  | _ => ⟨∅, by simp⟩

/-- Cells of row `i` already paid in Lean (H25 on rows 23–37, K2–K4 on row 36). -/
def s9PaidIndices (i : Fin 38) : Finset ℕ :=
  (s9Batch i).indices ∪
    (if i.val = 36 then K4.Row37K4.allSlots.toFinset else ∅)

/-- K2–K4's 653 cells of row 36, as they enter the assembly. -/
abbrev K4Paid : Prop := ∀ j ∈ K4.Row37K4.allSlots, H25.PaidIndex 36 j

theorem s9Paid_of (kpaid : K4Paid) (i : Fin 38) (j : ℕ) (hj : j ∈ s9PaidIndices i) :
    H25.PaidIndex i j := by
  rcases Finset.mem_union.mp hj with h | h
  · exact (s9Batch i).paid j h
  · by_cases hi : i.val = 36
    · have hi' : i = 36 := Fin.ext hi
      subst hi'
      exact kpaid j (List.mem_toFinset.mp (by simpa using h))
    · simp [hi] at h

theorem s9Paid (i : Fin 38) (j : ℕ) (hj : j ∈ s9PaidIndices i) : H25.PaidIndex i j :=
  s9Paid_of K4.Row37K4.paid_all i j hj

/-- The cells of row `i` that are not yet paid in Lean (in index order). -/
def s9Unpaid (i : Fin 38) : List ℕ :=
  (List.range (packedRow i).codes.length).filter (fun j => decide (j ∉ s9PaidIndices i))

theorem mem_s9Unpaid {i : Fin 38} {j : ℕ} :
    j ∈ s9Unpaid i ↔ j < (packedRow i).codes.length ∧ j ∉ s9PaidIndices i := by
  simp [s9Unpaid]

/-! ### S9 rows 23–37 (receipt route) -/

/-- Row receipts of S9 from row 23 on: hybrid grants from Q2, negative receipts from
H25's partition theorem, where `rest` pays exactly the cells of `s9Unpaid`. -/
theorem s9Receipts_of (kpaid : K4Paid) (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ i : Fin 38, 23 ≤ i.val → ∀ j ∈ s9Unpaid i, H25.PaidIndex i j) :
    Assembly.LowReceipts 23 where
  hybrid := Q2.s9LowReceiptsHybrid 23
  negative i hi :=
    H25.rowReceipt_of_partition pe i (· ∈ s9PaidIndices i) (s9Paid_of kpaid i)
      (fun j hj hn => rest i hi j (mem_s9Unpaid.mpr ⟨hj, hn⟩))

theorem s9Receipts (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ i : Fin 38, 23 ≤ i.val → ∀ j ∈ s9Unpaid i, H25.PaidIndex i j) :
    Assembly.LowReceipts 23 :=
  s9Receipts_of K4.Row37K4.paid_all pe rest

theorem s9From66 (kpaid : K4Paid) (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ i : Fin 38, 23 ≤ i.val → ∀ j ∈ s9Unpaid i, H25.PaidIndex i j)
    (n : ℕ) (hn : 1 ≤ n) (hl : ((frozenRow 23).band.lo : ℝ) ≤ logX n) (hu : logX n ≤ 130) :
    Good n :=
  Assembly.s9FromReceipts 23 (by decide) (s9Receipts_of kpaid pe rest) n hn hl hu

end LegendreP2.Final
