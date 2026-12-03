import SmoothPrices.LedgerCore
namespace K1Next.SmoothPrices.Uniform
open LegendreP2.Skeleton LegendreP2.Proofs LegendreP2.Final
noncomputable section
set_option maxHeartbeats 0
def step : ℚ := 1/10000
def square (b : BlockJob) : Bool := match b.model with | .square _ _ _=>true | _=>false
def job (b : BlockJob) : BlockJob :=
  if square b then {b with block:={b.block with oscillation:=b.block.oscillation+step}} else b
def plan (p : OuterPlan) := {p with jobs:=p.jobs.map job}
def SquareOsc (r : BandRow) (b : BlockJob) : Prop :=
  OnRow r fun n=>b.model.paysOscillation r n {b.block with oscillation:=b.block.oscillation+1/10000}
theorem square_osc (r : BandRow) (b : BlockJob) (sq : square b=true) :
    OscillationJob r (job b) ↔ SquareOsc r b := by simp only [job,sq,if_true];rfl
theorem other (b : BlockJob) (notSq : square b=false) : job b=b := by simp [job,notSq]
theorem paidOsc {r : BandRow} {b : BlockJob} (squarePaid : square b=true → SquareOsc r b)
    (ordinary : square b=false → OscillationJob r b) : OscillationJob r (job b) := by
  cases h : square b with
  | false => rw [other b h];exact ordinary h
  | true => exact (square_osc r b h).2 (squarePaid h)

theorem price {r : BandRow} {p : OuterPlan} (prices : ∀ b∈p.jobs,∀s∈b.block.steps,PrimeHeightJob r b s) :
    ∀ b∈(plan p).jobs,∀s∈b.block.steps,PrimeHeightJob r b s := by
  intro b hb
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hb
  unfold job
  split <;> exact prices old mem

theorem priceModel (b : BlockJob) : (job b).model=b.model := by unfold job;split <;> rfl
theorem originalOsc (r : BandRow) (values : Ledger.Heights) (j : ℕ) (b : BlockJob) :
    OscillationJob r (job (Ledger.editJob values j b)) ↔ OscillationJob r (job b) := by
  cases e : values[j]?.join with
  | none => simp only [Ledger.editJob,e]
  | some xs =>
    let b' : BlockJob := {b with block:={b.block with steps:=b.block.steps.mapIdx (Ledger.editStep xs)}}
    have same : square b'=square b := rfl
    change OscillationJob r (job (Ledger.editJob values j b)) ↔ _
    rw [Ledger.editJob,e]
    change OscillationJob r (job b') ↔ OscillationJob r (job b)
    cases z : square b <;> simp only [job,same,z,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem fromOriginal {r : BandRow} (p : OuterPlan) (values : Ledger.Heights)
    (oscs : ∀(j:ℕ) (b:BlockJob),p.jobs[j]?=some b → b.model≠.pointwise → OscillationJob r (job b)) :
    ∀b∈(plan (Ledger.plan p values)).jobs,b.model≠.pointwise → OscillationJob r b := by
  intro b hb hm
  obtain ⟨new,atNew,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,idx⟩ := List.mem_iff_getElem?.mp atNew
  rw [Ledger.atJob] at idx
  cases e : p.jobs[j]? with
  | none => simp [e] at idx
  | some old =>
    have eq : Ledger.editJob values j old=new := by simpa only [e,Option.map_some,Option.some.injEq] using idx
    subst new
    apply (originalOsc r values j old).2 (oscs j old e _)
    intro point
    exact hm ((priceModel _).trans ((Ledger.model _ _ _).trans point))
#print axioms square_osc
#print axioms price
#print axioms fromOriginal
end
end K1Next.SmoothPrices.Uniform
