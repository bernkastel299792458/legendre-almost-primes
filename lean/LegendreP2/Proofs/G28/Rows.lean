import LegendreP2.Skeleton.Bands

/-! U2t. Row, block and fine-cell dispatch for S5 ASSEMBLY §4,
S7 EXTENSION_PROOF §4 and S8 CERT_S8 §3. All indices refer to one fixed
plan per row. The square and tree parameters in an oscillation job are
the parameters of the very same block as in the individual prime prices. -/

namespace LegendreP2.Proofs.G28

open LegendreP2.Skeleton

abbrev RowId := (stage : UpperStage) × Fin stage.rows.length

def rowAt (id : RowId) : BandRow := id.1.rows[id.2]

/-- One proof for every fine cell using the chosen method. Block and cell
indices are zero-based, even for adjacent blocks with equal heights. -/
def CellPrices (r : BandRow) (p : OuterPlan) (method : OuterMethod) : Prop :=
  ∀ (b : Fin p.jobs.length), p.jobs[b].block.method = method →
    ∀ s : Fin p.jobs[b].block.steps.length,
      PrimeHeightJob r p.jobs[b] p.jobs[b].block.steps[s]

def SquareOscillations (r : BandRow) (p : OuterPlan) : Prop :=
  ∀ (b : Fin p.jobs.length) (radius cut share : ℚ),
    p.jobs[b].model = .square radius cut share → OscillationJob r p.jobs[b]

def TreeOscillations (r : BandRow) (p : OuterPlan) : Prop :=
  ∀ (b : Fin p.jobs.length) (level cut : ℚ) (first : ℕ),
    p.jobs[b].model = .oddTree level cut first → OscillationJob r p.jobs[b]

theorem registerRow (r : BandRow) (p : OuterPlan) (checked : p.check r = true)
    (prices : ∀ method, CellPrices r p method)
    (square : SquareOscillations r p) (tree : TreeOscillations r p) :
    NegativeRegistration r p := by
  refine ⟨checked, ?_, ?_⟩
  · intro j hj s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    exact prices _ ⟨i, hi⟩ rfl ⟨k, hk⟩
  · intro j hj h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
    cases hm : p.jobs[i].model with
    | pointwise => exact (h hm).elim
    | square radius cut share => exact square ⟨i, hi⟩ radius cut share hm
    | oddTree level cut first => exact tree ⟨i, hi⟩ level cut first hm

/-- The remaining analytic jobs receive exactly the inputs available at U2t.
These inputs are propositions, so passing them never changes the plan. -/
abbrev WithInputs (P : Prop) : Prop :=
  LegendreInputs.PrimeEstimates → RosserAPI → SelbergAPI → WheelAPI →
    FourierAPI → TailControl → P

section

variable (plans : RowId → OuterPlan)
    (checked : ∀ id, (plans id).check (rowAt id) = true)
    (prices : ∀ id method, WithInputs (CellPrices (rowAt id) (plans id) method))
    (square : ∀ id, WithInputs (SquareOscillations (rowAt id) (plans id)))
    (tree : ∀ id, WithInputs (TreeOscillations (rowAt id) (plans id)))

include plans checked prices square tree in
theorem registerOuterPlan (stage : UpperStage) (h : LegendreInputs.PrimeEstimates)
    (rosser : RosserAPI) (sq : SelbergAPI) (wheel : WheelAPI) (fourier : FourierAPI) (tail : TailControl)
    (r : BandRow) (hr : r ∈ stage.rows) :
    ∃ p : OuterPlan, NegativeRegistration r p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  let id : RowId := ⟨stage, i, hi⟩
  exact ⟨plans id, registerRow (rowAt id) (plans id) (checked id)
    (fun method => prices id method h rosser sq wheel fourier tail)
    (square id h rosser sq wheel fourier tail) (tree id h rosser sq wheel fourier tail)⟩

end

-- Check the original type (including argument order) after supplying the
-- explicitly outstanding hypotheses. Only the skeleton declaration's TYPE is used.
example (plans : RowId → OuterPlan)
    (checked : ∀ id, (plans id).check (rowAt id) = true)
    (prices : ∀ id method, WithInputs (CellPrices (rowAt id) (plans id) method))
    (square : ∀ id, WithInputs (SquareOscillations (rowAt id) (plans id)))
    (tree : ∀ id, WithInputs (TreeOscillations (rowAt id) (plans id))) :
    type_of% LegendreP2.Skeleton.registerOuterPlan :=
  registerOuterPlan plans checked prices square tree

#print axioms registerRow
#print axioms registerOuterPlan

end LegendreP2.Proofs.G28
