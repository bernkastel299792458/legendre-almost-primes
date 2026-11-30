import LegendreP2.Proofs.H25.Payment
import LegendreP2.Proofs.G22.T1b
import LegendreP2.Proofs.G17.B1
import LegendreP2.Proofs.G20.HardFourier
import LegendreP2.Proofs.G25.DataAllChecks

/-! S9 §5 and S5 ASSEMBLY §§1–2. Whole-block payment on the actual
prime interval. Pointwise blocks use the checked trees in step order.
For signed blocks the zero frequency and both transforms in the finite
Fourier estimate pay a single oscillation fee, independently of the knots. -/
namespace LegendreP2.Proofs.H25
open LegendreP2.Skeleton LegendreP2.Proofs.G25

/-- Exact arity prevents dropping a step at either end of a block. -/
def checkPointwiseSteps (r : BandRow) (b : ℚ) : List PaymentTree → List AbelStep → Bool
  | [], [] => true
  | p :: ps, e :: es => p.check r b e && checkPointwiseSteps r b ps es
  | _, _ => false

private theorem checkedSteps_paid {r : BandRow} {b : ℚ} (hb : r.hi = some b)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (ts : List PaymentTree)
    (es : List AbelStep) (ok : checkPointwiseSteps r b ts es = true) :
    ∀ e ∈ es, singletonPaid r n e := by
  induction ts generalizing es with
  | nil => cases es <;> simp_all [checkPointwiseSteps]
  | cons t ts ih =>
    cases es with
    | nil => simp
    | cons e es =>
      simp only [checkPointwiseSteps, Bool.and_eq_true] at ok
      obtain ⟨ht, hs⟩ := ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact t.sound hb ht n hn hc
      · exact ih es hs x h

def pointwiseBlockCheck (r : BandRow) (b : ℚ) (o : OuterBlock) (ts : List PaymentTree) : Bool :=
  stepsFit o.lo o.steps o.hi && decide (0 ≤ o.oscillation) && checkPointwiseSteps r b ts o.steps

theorem pointwiseBlockCheck_sound {r : BandRow} {b : ℚ} {o : OuterBlock}
    {ts : List PaymentTree} (hb : r.hi = some b) (ok : pointwiseBlockCheck r b o ts = true)
    (n : ℕ) (hn : 1 ≤ n) (hc : r.Contains (logX n)) (base : 1 < (r.kernel n).D)
    (mass : 0 ≤ r.unitMass n) : o.Sound r n := by
  simp only [pointwiseBlockCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact G22.block_of_singletons r n o base mass ok.1.1 ok.1.2
    (checkedSteps_paid hb n hn hc ts o.steps ok.2)

/-- The original block corresponding to every checked index in our
generator. Membership, block endpoints and the zero oscillation budget
all come from the same packed row. -/
theorem indexedPayment_block_sound (i : Fin 38) (j : ℕ) (t : PaymentTree)
    (ok : indexedPayment i j t = true) :
    ∃ c, (packedRow i).codes[j]? = some c ∧
      let r := (frozenRow i).band
      let o := blockOfCode r (packedRow i).grid c
      o ∈ (frozenReceipt i).blocks ∧
        ∀ n : ℕ, 1 ≤ n → r.Contains (logX n) → o.Sound r n := by
  obtain ⟨c, he, pay⟩ := indexedPayment_sound i j t ok
  let r := (frozenRow i).band
  let o := blockOfCode r (packedRow i).grid c
  have hmem : o ∈ (frozenReceipt i).blocks := List.mem_map_of_mem (List.mem_of_getElem? he)
  refine ⟨c, he, hmem, ?_⟩
  intro n hn hc
  have tab : r.Admissible := (lowTableChecks (frozenRow i) (List.getElem_mem ..)).1
  have ht : (0 : ℝ) < r.tau := Rat.cast_pos.mpr tab.2.1
  have hL : 0 < logX n := (Rat.cast_pos.mpr tab.1).trans_le hc.1
  have base : 1 < (r.kernel n).D := Real.one_lt_exp_iff.mpr (mul_pos ht hL)
  have hd : r.delta ≤ 1/2 := tab.2.2.2.2.1
  have hdq : r.delta ≤ (1 : ℚ) := hd.trans (by norm_num)
  have hd' : (r.delta : ℝ) ≤ 1 := by exact_mod_cast hdq
  have hm : 0 ≤ r.unitMass n := div_nonneg
    (mul_nonneg (by linarith : 0 ≤ 1-(r.delta : ℝ)) (by positivity)) (mul_pos ht hL).le
  obtain ⟨_, hz, hf⟩ := frozen_structure i (frozen_check i) o hmem
  apply G22.block_of_singletons r n o base hm hf (by rw [hz])
  intro e he'
  obtain rfl := List.mem_singleton.mp he'
  exact pay n hn hc

/-- A constant-term price and one normalized price for each frequency
1,...,K in the *whole* box. Each rational mode price includes the factor 2. -/
structure HardBlockBudget where
  dc : ℚ
  mode : List ℚ

def HardBlockBudget.check (p : HardBlockBudget) (m : OuterKernel) (o : OuterBlock) : Bool :=
  m.matches o.method && stepsFit o.lo o.steps o.hi &&
    decide (1 ≤ p.mode.length ∧ p.dc + p.mode.sum ≤ o.oscillation)

/-- The analytic interface specifies the *same signed remainder* as the
singleton bounds. Each frequency cap refers to the same genuine box and
to its actual mean-window length. -/
structure HardBlockRealization (r : BandRow) (n : ℕ) (o : OuterBlock)
    (model : OuterKernel) (p : HardBlockBudget) where
  box : FourierBox
  leftWeight : ℕ → ℂ
  rightWeight : ℕ → ℂ
  X : ℝ
  width : ℝ
  theta : ℝ
  price : ℕ → ℝ
  width_nonneg : 0 ≤ width
  majorant : FrequencyMajorant box.left box.right (fun u => ‖leftWeight u‖)
    (fun v => ‖rightWeight v‖) X width price
  signed_le :
    (∑ q ∈ (LegendreInputs.primesLT (r.cut n o.hi)).filter (fun q : ℕ => r.cut n o.lo ≤ (q : ℝ)),
      model.remainderAt r n q) ≤ ‖sawSum box.left box.right leftWeight rightWeight X theta -
        sawSum box.left box.right leftWeight rightWeight (X+width) theta‖
  dc_bound : (∑ u ∈ box.left, ‖leftWeight u‖) * (∑ v ∈ box.right, ‖rightWeight v‖) /
    (p.mode.length + 1 : ℝ) ≤ r.unitMass n * p.dc
  mode_bound : ∀ j : Fin p.mode.length, 2 * (price (j.val+1) *
    hardPrice p.mode.length (j.val+1) width (box.u₀*box.v₀)) ≤
      r.unitMass n * (p.mode[j.val] : ℝ)

theorem HardBlockBudget.sound {r : BandRow} {n : ℕ} {o : OuterBlock} {model : OuterKernel}
    {p : HardBlockBudget} (ok : p.check model o = true) (w : HardBlockRealization r n o model p)
    (base : 1 < (r.kernel n).D) (mass : 0 ≤ r.unitMass n)
    (fine : ∀ e ∈ o.steps, model.paysStep r n e) : o.Sound r n := by
  simp only [HardBlockBudget.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply G22.block_of_signed r n o model base ok.1.2 fine
  have hard := G20.hardFourier_bound G17.vaalerBound w.box w.leftWeight w.rightWeight
    w.X w.width w.theta p.mode.length w.price w.width_nonneg ok.2.1 w.majorant
  let f (k : ℕ) := 2 * (w.price k * hardPrice p.mode.length k w.width (w.box.u₀*w.box.v₀))
  have index : ∑ k ∈ Finset.Icc 1 p.mode.length, f k =
      ∑ j : Fin p.mode.length, f (j.val+1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simpa [Nat.add_comm] using Finset.sum_range (n := p.mode.length) (fun k => f (1+k))
  have modes := Finset.sum_le_sum (s := Finset.univ) (fun j _ => w.mode_bound j)
  have exactSum : (∑ j : Fin p.mode.length, (p.mode[j.val] : ℝ)) = (p.mode.sum : ℝ) := by
    have h : (∑ j : Fin p.mode.length, p.mode[j.val]) = p.mode.sum := by
      rw [← List.sum_ofFn, List.ofFn_getElem]
    exact_mod_cast h
  have budget : (p.dc : ℝ) + p.mode.sum ≤ o.oscillation := by exact_mod_cast ok.2.2
  unfold OuterKernel.paysOscillation
  apply (w.signed_le.trans hard).trans
  rw [Finset.mul_sum _ _ (2:ℝ)]
  change _ + ∑ k ∈ Finset.Icc 1 p.mode.length, f k ≤ _
  rw [index]
  rw [← Finset.mul_sum _ _ (r.unitMass n), exactSum] at modes
  exact (add_le_add w.dc_bound modes).trans ((mul_add ..).symm.trans_le
    (mul_le_mul_of_nonneg_left budget mass))

end LegendreP2.Proofs.H25
