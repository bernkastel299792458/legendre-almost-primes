import LegendreP2.Skeleton.Band

/-! S5 ASSEMBLY §§1–4, V6 certificate_audit §3 and V7 certificate_audit.
Receipts keep the four global operations separate: weighted root/marked
lower bounds, payment for bad squares, one height per reciprocal-prime step,
and one oscillation charge per entire selected outer block. -/
namespace LegendreP2.Skeleton

structure PositiveReceipt where
  root : ℚ
  marked : ℚ
  bad : ℚ

def PositiveReceipt.check (p : PositiveReceipt) (r : BandRow) : Bool :=
  decide (r.grant ≤ p.root + p.marked - p.bad)

noncomputable def rootTotal (r : BandRow) (n : ℕ) : ℝ :=
  let k := r.kernel n
  weightedTotal n r.delta (fun m => k.W * siftIndicator m k.Z)

def PositiveReceipt.Sound (p : PositiveReceipt) (r : BandRow) (n : ℕ) : Prop :=
  r.unitMass n * p.root ≤ rootTotal r n ∧
  r.unitMass n * p.marked ≤ positiveTotal n r.delta (r.kernel n) - rootTotal r n ∧
  badTotal n r.delta (r.kernel n) ≤ r.unitMass n * p.bad

theorem PositiveReceipt.bound (p : PositiveReceipt) (r : BandRow) (n : ℕ)
    (hc : p.check r = true) (hs : p.Sound r n) (hm : 0 ≤ r.unitMass n) :
    r.unitMass n * r.grant ≤ positiveTotal n r.delta (r.kernel n) - badTotal n r.delta (r.kernel n) := by
  have hq : r.grant ≤ p.root + p.marked - p.bad := of_decide_eq_true hc
  have h : (r.grant : ℝ) ≤ (p.root : ℝ) + p.marked - p.bad := by exact_mod_cast hq
  obtain ⟨h1,h2,h3⟩ := hs
  linarith [mul_le_mul_of_nonneg_left h hm]

structure AbelStep where
  lo : ℚ
  hi : ℚ
  height : ℚ
  errLo : ℚ
  logUpper : ℚ

inductive OuterMethod
  | wheel | absoluteSquare | phaseSquare | mixedSquare | rosser
  | fourierSquare | fourierRosser
  deriving DecidableEq, Repr

structure OuterBlock where
  lo : ℚ
  hi : ℚ
  method : OuterMethod
  steps : List AbelStep
  oscillation : ℚ

structure NegativeReceipt where
  blocks : List OuterBlock
  lastError : ℚ

def stepsFit : ℚ → List AbelStep → ℚ → Bool
  | a, [], b => decide (a = b)
  | a, s :: tail, b =>
      decide (a = s.lo ∧ 0 < a ∧ a < s.hi ∧ 0 ≤ s.height ∧ 0 ≤ s.errLo) &&
        stepsFit s.hi tail b

def blocksFit : ℚ → List OuterBlock → ℚ → Bool
  | a, [], b => decide (a = b)
  | a, s :: tail, b =>
      decide (a = s.lo ∧ a < s.hi ∧ 0 ≤ s.oscillation) &&
        stepsFit a s.steps s.hi && blocksFit s.hi tail b

/-- prev is the height immediately to the left. The terminal coefficient
telescopes against height zero to the right of the final endpoint. -/
def abelCharge (lastError : ℚ) : ℚ → List AbelStep → ℚ
  | prev, [] => |prev| * lastError
  | prev, s :: tail => |s.height-prev| * s.errLo +
      s.height * s.logUpper + abelCharge lastError s.height tail

def NegativeReceipt.amount (p : NegativeReceipt) : ℚ :=
  abelCharge p.lastError 0 (p.blocks.flatMap OuterBlock.steps) +
    (p.blocks.map OuterBlock.oscillation).sum

def NegativeReceipt.check (p : NegativeReceipt) (r : BandRow) : Bool :=
  blocksFit r.b p.blocks r.U && decide (0 ≤ p.lastError ∧ p.amount ≤ r.cost)

noncomputable def BandRow.cut (r : BandRow) (n : ℕ) (e : ℚ) : ℝ :=
  (r.kernel n).D ^ (e : ℝ)

noncomputable def outerDebit (r : BandRow) (n : ℕ) (a b : ℚ) : ℝ :=
  let k := r.kernel n
  weightedTotal n r.delta (fun m => ∑ q ∈ primeBand m (r.cut n a) (r.cut n b),
    markCharge k q (m / q))

noncomputable def stepCost (r : BandRow) (n : ℕ) (s : AbelStep) : ℝ :=
  s.height * (LegendreInputs.Hleft (r.cut n s.hi) - LegendreInputs.Hleft (r.cut n s.lo))

def OuterBlock.Sound (s : OuterBlock) (r : BandRow) (n : ℕ) : Prop :=
  outerDebit r n s.lo s.hi ≤
    r.unitMass n * ((s.steps.map (stepCost r n)).sum + s.oscillation)

def knotOK (x : ℝ) (err : ℚ) : Prop :=
  |LegendreInputs.Hleft x - Real.log (Real.log x) - LegendreInputs.mertensConstant| ≤ err

def NegativeReceipt.Knots (p : NegativeReceipt) (r : BandRow) (n : ℕ) : Prop :=
  (∀ s ∈ p.blocks.flatMap OuterBlock.steps,
    knotOK (r.cut n s.lo) s.errLo ∧ Real.log ((s.hi : ℝ) / s.lo) ≤ s.logUpper) ∧
  knotOK (r.cut n r.U) p.lastError

/-- T1a · S5 ASSEMBLY §§1,4 and V7 certificate_audit. Dependencies:
partition of primeBand by half-open blocks, distributivity of finite sums,
block.Sound. 200–450 lines, medium. Oscillation can be used only once. -/
theorem combineOuter (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hb : ∀ s ∈ p.blocks, s.Sound r n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n *
      (((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum +
        ((p.blocks.map OuterBlock.oscillation).sum : ℚ)) := by sorry

/-- T2b · S5 ASSEMBLY §4, V6 certificate_audit §3. Dependencies: strict
prime prefixes, finite Abel identity with first, last and internal jumps,
log of positive powers. 250–650 lines, medium. Valid also on overlapping L rows. -/
theorem freezeAbel (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hbase : 1 < (r.kernel n).D) (hf : blocksFit r.b p.blocks r.U = true)
    (hr : 0 ≤ p.lastError) (hk : p.Knots r n) :
    ((p.blocks.flatMap OuterBlock.steps).map (stepCost r n)).sum ≤
      (abelCharge p.lastError 0 (p.blocks.flatMap OuterBlock.steps) : ℝ) := by sorry

theorem NegativeReceipt.bound (p : NegativeReceipt) (r : BandRow) (n : ℕ)
    (hc : p.check r = true) (hk : p.Knots r n) (hb : ∀ s ∈ p.blocks, s.Sound r n)
    (hbase : 1 < (r.kernel n).D) (hm : 0 ≤ r.unitMass n) :
    negativeTotal n r.delta (r.kernel n) ≤ r.unitMass n * r.cost := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have tab := freezeAbel p r n hbase hc.1 hc.2.1 hk
  have hd : (p.amount : ℝ) ≤ (r.cost : ℝ) := by exact_mod_cast hc.2.2
  apply (combineOuter p r n hbase hc.1 hb).trans
  apply mul_le_mul_of_nonneg_left _ hm
  rw [amount, Rat.cast_add] at hd
  linarith only [tab, hd]

/-- Actual cost at one exterior prime, BEFORE multiplying by any Abel density. -/
noncomputable def outerCharge (r : BandRow) (n q : ℕ) : ℝ :=
  weightedTotal n r.delta (fun m => if q ∣ m then markCharge (r.kernel n) q (m/q) else 0)

noncomputable def singletonPaid (r : BandRow) (n : ℕ) (s : AbelStep) : Prop :=
  ∀ q : ℕ, q ∈ LegendreInputs.primesLT (r.cut n s.hi) → r.cut n s.lo ≤ (q : ℝ) →
    outerCharge r n q ≤ r.unitMass n * s.height / q

/-- L8 · S9 PROOF §§1,5; S1 (4a). Dependencies: strict prime-prefix
partition, finite summation by exterior q and division by q. 110–260 lines,
medium. S9 can combine main and first-moment fees into one height per cell. -/
theorem block_of_singletons (r : BandRow) (n : ℕ) (b : OuterBlock)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (hf : stepsFit b.lo b.steps b.hi = true) (hfee : 0 ≤ b.oscillation)
    (hs : ∀ s ∈ b.steps, singletonPaid r n s) : b.Sound r n := by sorry

end LegendreP2.Skeleton
