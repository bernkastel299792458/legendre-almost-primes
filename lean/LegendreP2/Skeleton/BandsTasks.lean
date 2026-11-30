import LegendreP2.Skeleton.BandsBranches

/-! Task boundaries for S5 ASSEMBLY, S7 EXTENSION_PROOF and S8 CERT_S8.
Positive and negative registration are separate. Within each registration every
task takes exactly the same immutable receipt value or its specified projection. -/
namespace LegendreP2.Skeleton

def OnRow (r : BandRow) (F : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → F n

def RootJob (r : BandRow) (p : PositiveReceipt) : Prop :=
  OnRow r fun n => r.unitMass n * p.root ≤ rootTotal r n

def MarkedJob (r : BandRow) (p : PositiveReceipt) : Prop :=
  OnRow r fun n => r.unitMass n * p.marked ≤
    positiveTotal n r.delta (r.kernel n) - rootTotal r n

def BadSquareJob (r : BandRow) (p : PositiveReceipt) : Prop :=
  OnRow r fun n => badTotal n r.delta (r.kernel n) ≤ r.unitMass n * p.bad

structure PositiveRegistration (r : BandRow) (p : PositiveReceipt) : Prop where
  check : p.check r = true
  root : RootJob r p
  marked : MarkedJob r p
  bad : BadSquareJob r p

theorem upperPositiveReceipts (r : BandRow) (p : PositiveReceipt)
    (reg : PositiveRegistration r p) : p.check r = true ∧ OnRow r (p.Sound r) :=
  ⟨reg.check, fun n hn hc => ⟨reg.root n hn hc, reg.marked n hn hc, reg.bad n hn hc⟩⟩

structure BlockJob where
  block : OuterBlock
  model : OuterKernel

structure OuterPlan where
  jobs : List BlockJob
  lastError : ℚ
  logOrder : ℕ

def OuterPlan.receipt (p : OuterPlan) : NegativeReceipt := ⟨p.jobs.map BlockJob.block, p.lastError⟩

/-- All exterior knots in the high rows lie in an analytic endpoint tier.
The finer inner-prime loops below exp(7) use their own finite tables. -/
def highEndpointCheck (r : BandRow) (e err : ℚ) : Bool :=
  let t := r.lo*r.tau*e
  let c : ℚ := if 23 ≤ t then 21/100 else if 11 ≤ t then 1 else 5/2
  decide (0 < e ∧ 7 ≤ t ∧ c ≤ err*t^3)

def highStepCheck (r : BandRow) (terms : ℕ) (s : AbelStep) : Bool :=
  highEndpointCheck r s.lo s.errLo &&
    decide (0 < s.lo ∧ s.lo < s.hi ∧ 0 ≤ s.logUpper ∧ s.hi ≤ s.lo * expLowerSum s.logUpper terms)

def OuterPlan.knotCheck (p : OuterPlan) (r : BandRow) : Bool :=
  highEndpointCheck r r.U p.lastError &&
    (p.receipt.blocks.flatMap OuterBlock.steps).all (highStepCheck r p.logOrder)

def OuterPlan.check (p : OuterPlan) (r : BandRow) : Bool :=
  (p.receipt.check r && p.jobs.all (fun j => (j.model.matches j.block.method &&
    stepsFit j.block.lo j.block.steps j.block.hi) && decide (0 ≤ j.block.oscillation))) &&
    p.knotCheck r

def KnotJob (r : BandRow) (p : OuterPlan) : Prop := OnRow r (p.receipt.Knots r)

/-- U2a · S5 ASSEMBLY §4, S7/S8 exterior q knots. Dependencies: h7,h11,h23,
expLowerSum_sound and real casts. 180–430 lines, medium. The hypotheses of
this validator are entirely rational; the interior p grid is a separate job. -/
theorem highKnotSound (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r.Admissible)
    (p : OuterPlan) (ck : p.knotCheck r = true) : KnotJob r p := by sorry

def PrimeHeightJob (r : BandRow) (j : BlockJob) (s : AbelStep) : Prop :=
  OnRow r fun n => j.model.paysStep r n s

def OscillationJob (r : BandRow) (j : BlockJob) : Prop :=
  OnRow r fun n => j.model.paysOscillation r n j.block

structure NegativeRegistration (r : BandRow) (p : OuterPlan) : Prop where
  check : p.check r = true
  price : ∀ j ∈ p.jobs, ∀ s ∈ j.block.steps, PrimeHeightJob r j s
  osc : ∀ j ∈ p.jobs, j.model ≠ .pointwise → OscillationJob r j

theorem pointwiseOsc (r : BandRow) (n : ℕ) (b : OuterBlock)
    (hm : 0 ≤ r.unitMass n) (hf : 0 ≤ b.oscillation) :
    OuterKernel.pointwise.paysOscillation r n b := by
  have hc : (0 : ℝ) ≤ b.oscillation := by exact_mod_cast hf
  simpa only [OuterKernel.paysOscillation, OuterKernel.remainderAt,
    Finset.sum_const_zero] using mul_nonneg hm hc

theorem upperNegativeReceipts (h : LegendreInputs.PrimeEstimates) (r : BandRow) (hr : r.Admissible)
    (p : OuterPlan) (reg : NegativeRegistration r p)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (hd : 1 < (r.kernel n).D)
    (hm : 0 ≤ r.unitMass n) : negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  have hall := reg.check
  simp only [OuterPlan.check, Bool.and_eq_true] at hall
  apply p.receipt.bound r n hall.1.1 (highKnotSound h r hr p hall.2 n hn hc) _ hd hm
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have hf := List.all_eq_true.mp hall.1.2 j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  apply block_of_signed r n j.block j.model hd hf.1.2
    (fun s hs => reg.price j hj s hs n hn hc)
  by_cases hm' : j.model = .pointwise
  · rw [hm']
    exact pointwiseOsc r n j.block hm hf.2
  · exact reg.osc j hj hm' n hn hc

end LegendreP2.Skeleton
