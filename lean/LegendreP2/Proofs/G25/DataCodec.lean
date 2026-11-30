import LegendreP2.Proofs.G25.DataRounding
import LegendreP2.Skeleton.LowData
import LegendreP2.Skeleton.BandsLedger

/-! S9 §5. A fixed row of frozen heights carries its mesh, selected methods
and small endpoint fees. The two rational formulae for the remaining fields
allow separate proofs of the analytic endpoint bounds. -/
namespace LegendreP2.Proofs.G25
open LegendreP2.Skeleton

def frozenRow (i : Fin 38) : LowRow :=
  lowRows[i.val]'(by change i.val < 38; exact i.isLt)

def ledgerScale : ℕ := 10^20

structure PackedRow where
  grid : ℕ
  /-- Entry 0 is a wheel. A positive entry j selects square parameters j−1. -/
  recipes : List (ℚ × ℚ)
  codes : List ℕ
  smallLast : ℕ

/-- Mixed-radix layout, least significant first: method, small error,
height, lower node, upper node. The last two use the common mesh denominator. -/
def recipeNumber (c : ℕ) := c % 1000
def smallFee (c : ℕ) := (c / 1000) % ledgerScale
def cellHeight (c : ℕ) : ℚ :=
  (((c / (1000 * ledgerScale)) % (100 * ledgerScale) : ℕ) : ℚ) / ledgerScale
def edgePair (c : ℕ) := c / (100000 * ledgerScale^2)
def cellLo (grid c : ℕ) : ℚ := ((edgePair c % (grid + 1) : ℕ) : ℚ) / grid
def cellHi (grid c : ℕ) : ℚ := ((edgePair c / (grid + 1) : ℕ) : ℚ) / grid

def endpointError (r : BandRow) (e : ℚ) (small : ℕ) : ℚ :=
  let t := r.lo * r.tau * e
  if 7 ≤ t then knotTierError t else (small : ℚ) / ledgerScale

def stepOfCode (r : BandRow) (grid c : ℕ) : AbelStep :=
  let lo := cellLo grid c
  let hi := cellHi grid c
  ⟨lo, hi, cellHeight c, endpointError r lo (smallFee c), knotLogUpper lo hi⟩

def blockOfCode (r : BandRow) (grid c : ℕ) : OuterBlock :=
  let e := stepOfCode r grid c
  ⟨e.lo, e.hi, if recipeNumber c = 0 then .wheel else .phaseSquare, [e], 0⟩

def PackedRow.receipt (p : PackedRow) (r : BandRow) : NegativeReceipt :=
  ⟨p.codes.map (blockOfCode r p.grid), endpointError r r.U p.smallLast⟩

/-- Decode the two square radii (absent for a wheel). The generator checks
the selector and both rational parameters against the source TSV for each cell. -/
def PackedRow.squareRadii (p : PackedRow) (c : ℕ) : Option (ℚ × ℚ) :=
  match recipeNumber c with
  | 0 => none
  | n+1 => p.recipes[n]?

private theorem fit_member {a z : ℚ} {bs : List OuterBlock}
    (h : blocksFit a bs z = true) {b : OuterBlock} (hb : b ∈ bs) :
    stepsFit b.lo b.steps b.hi = true := by
  induction bs generalizing a with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [blocksFit, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1.1.1 ▸ h.1.2
    · exact ih h.2 hb

theorem PackedRow.structure_of_check (p : PackedRow) (r : BandRow)
    (hc : (p.receipt r).check r = true) (b : OuterBlock) (hb : b ∈ (p.receipt r).blocks) :
    (b.method = .wheel ∨ b.method = .phaseSquare) ∧ b.oscillation = 0 ∧
    stepsFit b.lo b.steps b.hi = true := by
  simp only [NegativeReceipt.check, Bool.and_eq_true] at hc
  have fit := fit_member hc.1 hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  refine ⟨?_, rfl, fit⟩
  by_cases h : recipeNumber c = 0 <;> simp [blockOfCode, h]

end LegendreP2.Proofs.G25
