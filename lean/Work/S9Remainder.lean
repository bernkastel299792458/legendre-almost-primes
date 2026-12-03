import RowExtension
import NewPayments27
import NewPayments28
import NewPayments29
import NewPayments30
import NewPayments31
import JoinRepriced

namespace S9Work
open LegendreP2 LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Proofs.G25

structure Revision (i : Fin 38) where
  heights : List ℚ
  debit : ℚ
  budget : Repriced.budgetOK i heights debit = true
  slots : List ℕ
  paid : ∀ j ∈ slots, Repriced.WindowPrice i heights j

abbrev Plan (i : Fin 38) := Option (Revision i)

def revision : (i : Fin 38) → Plan i
  | ⟨26,_⟩ => some ⟨RevisedRow27.heights, RevisedRow27.debit, RevisedRow27.budget,
      RevisedRow27.Hard.slots, RevisedRow27.Hard.paid⟩
  | ⟨27,_⟩ => some ⟨RevisedRow28.heights, RevisedRow28.debit, RevisedRow28.budget,
      RevisedRow28.Hard.slots, RevisedRow28.Hard.paid⟩
  | ⟨28,_⟩ => some ⟨RevisedRow29.heights, RevisedRow29.debit, RevisedRow29.budget,
      RevisedRow29.Hard.slots, RevisedRow29.Hard.paid⟩
  | ⟨29,_⟩ => some ⟨RevisedRow30.heights, RevisedRow30.debit, RevisedRow30.budget,
      RevisedRow30.Hard.slots ++ S9A.Row30.slots, fun j hj =>
        (List.mem_append.mp hj).elim (RevisedRow30.Hard.paid j) (S9A.Row30.paidRevised j)⟩
  | ⟨30,_⟩ => some ⟨RevisedRow31.heights, RevisedRow31.debit, RevisedRow31.budget,
      RevisedRow31.Hard.slots, RevisedRow31.Hard.paid⟩
  | _ => none

def remaining {i : Fin 38} (model : Plan i) (batch : H25.PaidBatch i) : List ℕ :=
  (List.range (packedRow i).codes.length).filter (fun j => match model with
    | none => decide (j ∉ Extension.registered i batch)
    | some r => decide (j ∉ r.slots ∧ ¬ (j ∈ Extension.registered i batch ∧
        (rowStep i ((packedRow i).codes[j]!)).height ≤ r.heights[j]!)))

def claim {i : Fin 38} (model : Plan i) (j : ℕ) : Prop := match model with
  | none => H25.PaidIndex i j
  | some r => Repriced.WindowPrice i r.heights j

theorem row (pe : LegendreInputs.PrimeEstimates) (i : Fin 38) (hi : 23 ≤ i.val)
    (model : Plan i) (batch : H25.PaidBatch i)
    (paid : ∀ j ∈ remaining model batch, claim model j) : Extension.RowGoal i := by
  cases model with
  | none =>
    apply Extension.frozenRowGoal pe i hi batch
    intro j hj ho
    exact paid j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true ho⟩)
  | some r =>
    apply Repriced.withGrant pe i (by omega) r.heights r.debit r.budget
    apply Extension.fillRevised _ _ batch r.slots r.paid
    intro j hj hl hf
    exact paid j (List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true ⟨hl,hf⟩⟩)

theorem main (batch : (i : Fin 38) → H25.PaidBatch i)
    (h : LegendreInputs.Dusart56) (s8 : Final.S8Neg) (k1 : Final.Pending)
    (paid : ∀ i : Fin 38, 23 ≤ i.val → ∀ j ∈ remaining (revision i) (batch i),
      claim (revision i) j) : LegendreAlmostPrime :=
  Extension.mainOfRows h s8 k1 (fun pe i hi => row pe i hi _ _ (paid i hi))

#print axioms main
end S9Work

