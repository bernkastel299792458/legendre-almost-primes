import SmoothPrices.Uniform
namespace K1Next.SmoothPrices.S8Credit
open LegendreP2.Skeleton LegendreP2.Proofs
noncomputable section

def lift (fee : ℚ) (b : BlockJob) : BlockJob :=
  if Uniform.square b then {b with block := {b.block with oscillation := b.block.oscillation + fee}} else b

def adjust (p : OuterPlan) (fee : ℚ) : OuterPlan := {p with jobs := p.jobs.map (lift fee)}

def SquareOsc (r : BandRow) (fee : ℚ) (b : BlockJob) :=
  OnRow r fun n => b.model.paysOscillation r n {b.block with oscillation := b.block.oscillation + fee}

theorem mono {r : BandRow} (admissible : r.Admissible) (degree : r.DegreeOK)
    {smaller larger : ℚ} (cost : smaller ≤ larger) {b : BlockJob}
    (paid : SquareOsc r smaller b) : SquareOsc r larger b := by
  intro n hn hc
  have mass := (G21.band_geometry r n hn hc admissible degree).2.2.le
  have fees : b.block.oscillation+smaller ≤ b.block.oscillation+larger := add_le_add le_rfl cost
  apply (paid n hn hc).trans
  exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr fees) mass

theorem restore {r : BandRow} {p : OuterPlan} {values : Ledger.Heights} {fee : ℚ}
    (original : ∀ (j : ℕ) (b : BlockJob), p.jobs[j]? = some b → b.model ≠ .pointwise →
      OscillationJob r (lift fee b)) :
    ∀b∈(adjust (Ledger.plan p values) fee).jobs,b.model ≠ .pointwise → OscillationJob r b := by
  intro b hb nonpoint
  obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hraw
  rw [Ledger.atJob] at hj
  cases e : p.jobs[j]? with
  | none => simp [e] at hj
  | some old =>
    have id : Ledger.editJob values j old = raw := by
      simpa only [e,Option.map_some,Option.some.injEq] using hj
    subst raw
    have same : Uniform.square (Ledger.editJob values j old)=Uniform.square old := by
      simp only [Uniform.square,Ledger.model]
    have model : (lift fee (Ledger.editJob values j old)).model = old.model := by
      unfold lift
      split <;> exact Ledger.model _ _ _
    have src := original j old e (fun p => nonpoint (model.trans p))
    unfold lift at src ⊢
    rw [same]
    split <;> rename_i h
    · rw [if_pos h] at src
      unfold Ledger.editJob
      split <;> exact src
    · rw [if_neg h] at src
      exact (Ledger.osc values j old).2 src

theorem heights {r : BandRow} {p : OuterPlan} {fee : ℚ}
    (paid : ∀ b ∈ p.jobs, ∀ s ∈ b.block.steps, PrimeHeightJob r b s) :
    ∀ b ∈ (adjust p fee).jobs, ∀ s ∈ b.block.steps, PrimeHeightJob r b s := by
  intro b hb
  obtain ⟨old, inside, rfl⟩ := List.mem_map.mp hb
  unfold lift
  split <;> exact paid old inside

#print axioms restore
#print axioms heights
#print axioms mono
end
end K1Next.SmoothPrices.S8Credit
