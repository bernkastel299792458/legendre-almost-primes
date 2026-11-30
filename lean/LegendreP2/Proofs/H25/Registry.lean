import LegendreP2.Proofs.H25.RowAssembly
import LegendreP2.Proofs.H25.PrefixCell
import LegendreP2.Proofs.H25.PrefixBank
import LegendreP2.Proofs.H25.LargeWheel
import LegendreP2.Proofs.H25.Payment
import LegendreP2.Proofs.G25.PriorityProfile
import LegendreP2.Proofs.G25.PriorityCells

/-! S9 §5, L9. Register successful checks by their original zero-based
indices. Finset union gives an exact, duplicate-free count and an
explicit complement for the row theorem. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

structure PaidBatch (i : Fin 38) where
  indices : Finset ℕ
  paid : ∀ j ∈ indices, PaidIndex i j

def PaidBatch.ofList {i : Fin 38} {α : Type} (xs : List α) (key : α → ℕ)
    (proof : ∀ x ∈ xs, PaidIndex i (key x)) : PaidBatch i where
  indices := (xs.map key).toFinset
  paid j hj := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact proof x hx

def PaidBatch.merge {i : Fin 38} (a b : PaidBatch i) : PaidBatch i where
  indices := a.indices ∪ b.indices
  paid j hj := (Finset.mem_union.mp hj).elim (a.paid j) (b.paid j)

def treeBatch (i : Fin 38) (xs : List (ℕ × PaymentTree))
    (checked : xs.all (fun x => indexedPayment i x.1 x.2) = true) : PaidBatch i :=
  PaidBatch.ofList xs Prod.fst fun x hx =>
    paidIndex_intro (indexedPayment_sound i x.1 x.2 (List.all_eq_true.mp checked x hx))

def largeBatch (i : Fin 38) (js : List ℕ) (checked : js.all (largeAt i) = true) : PaidBatch i :=
  PaidBatch.ofList js id fun j hj => paidIndex_intro (largeAt_sound i j (List.all_eq_true.mp checked j hj))

def prefixAt (i : Fin 38) (v : ℕ × ℕ × ℕ) : Bool :=
  let r := (frozenRow i).band
  match (packedRow i).codes[v.1]?, r.hi with
  | some c, some hi => prefixCellCheck (Prefix.lookupTable v.2.1) v.2.2 r hi (rowStep i c)
  | _, _ => false

theorem prefixAt_paid (i : Fin 38) (v : ℕ × ℕ × ℕ) (ok : prefixAt i v = true) : PaidIndex i v.1 := by
  intro c hc n hn hw
  unfold prefixAt at ok
  cases hh : (frozenRow i).band.hi with
  | none => simp [hc,hh] at ok
  | some hi =>
    simp only [hc,hh] at ok
    have tab := lowTableChecks (frozenRow i) (List.getElem_mem ..)
    have val := (G21.band_geometry _ n hn hw tab.1 (verifiedDegree _ _ tab.2.1)).1
    exact prefixCell_paid _ _ hh ok n hn hw val fun q hq =>
      cell_outer_domain _ _ n q c (frozen_check i) (List.mem_of_getElem? hc) val hq.1 hq.2

def prefixBatch (i : Fin 38) (xs : List (ℕ × ℕ × ℕ))
    (ok : xs.all (prefixAt i) = true) : PaidBatch i :=
  PaidBatch.ofList xs Prod.fst fun x hx => prefixAt_paid i x (List.all_eq_true.mp ok x hx)

def priorityBatch (i : Fin 38) : PaidBatch i where
  indices := (((priorityCells ++ priorityProfileCells).filter (fun v => v.1 == i)).map Prod.snd).toFinset
  paid j hj := by
    obtain ⟨⟨k,l⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    obtain ⟨ha,hki⟩ := List.mem_filter.mp hm
    have heq : k = i := eq_of_beq hki
    subst k
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨c,hc,_,_,hp⟩ := priorityCells_paid i l h
      exact paidIndex_intro ⟨c,hc,hp⟩
    · obtain ⟨c,hc,_,_,hp⟩ := priorityProfile_job h
      exact paidIndex_intro ⟨c,hc,hp⟩

theorem PaidBatch.receipt {i : Fin 38} (b : PaidBatch i) (pe : LegendreInputs.PrimeEstimates)
    (rest : ∀ j, j < (packedRow i).codes.length → j ∉ b.indices → PaidIndex i j) :
    FrozenRowReceipt i :=
  rowReceipt_of_partition pe i (· ∈ b.indices) b.paid rest

def PaidBatch.completeCheck {i : Fin 38} (b : PaidBatch i) : Bool :=
  (List.range (packedRow i).codes.length).all fun j => decide (j ∈ b.indices)

/-- A worker merge pays a whole row once every original in-range index
occurs. Extra or repeated indices cannot compensate for a missing cell. -/
theorem PaidBatch.completeReceipt {i : Fin 38} (b : PaidBatch i)
    (pe : LegendreInputs.PrimeEstimates) (ok : b.completeCheck = true) : FrozenRowReceipt i :=
  b.receipt pe fun j hj miss => (miss (of_decide_eq_true
    (List.all_eq_true.mp ok j (List.mem_range.mpr hj)))).elim

end LegendreP2.Proofs.H25
