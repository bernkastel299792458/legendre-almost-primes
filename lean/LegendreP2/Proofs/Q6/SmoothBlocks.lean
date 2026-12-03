import LegendreP2.Proofs.Q6.SmoothBox

/-! Q6 · whole-block oscillation for δ>0: Fourier-Rosser (odd tree) and Fourier-square kernels.

S8 CERT_S8 §§1–3. These are the δ>0 counterparts of `G28.oddTree_block_of_boxes` (hard odd tree)
and `G28.squareOsc_of_split` (hard square). The signed remainder of the *same* block model as in
the skeleton's `OuterKernel.remainderAt` is split into a separated box cover; every box needs one
uniform frequency majorant (`FrequencyMajorant`, exactly the object the hard checkers produce) and
the scalar tariff is the G20 smooth tariff `2·Σ' price(k)·smoothPrice(k)`, with no DC term.

* odd tree: moduli `2qd`, phase `x/2`, window `n`, averaging `δn`; the reduced moduli `d<128`
  are paid absolutely (G16 `lattice_smooth` gives `|latticeError| ≤ 1`), as in the hard checker.
* square: moduli `q·m`, `m ∈ lcmSupport` with the grouped coefficient `lcmCoeff`, phase `x`,
  window `2n`, averaging `2δn`. -/

namespace LegendreP2.Proofs.Q6
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

private theorem blockPrimes_pos {r : BandRow} {n : ℕ} {j : OuterBlock} {q : ℕ}
    (hq : q ∈ blockPrimes r n j) : 0 < q :=
  (Nat.mem_primesBelow.mp (mem_filter.mp hq).1).2.pos

private theorem oddModuli_pos {z : ℝ} {d : ℕ} (hd : d ∈ oddModuli z) : 0 < d :=
  (oddModuli_odd hd).pos

/-- Smooth small moduli: at most 64 reduced moduli below 128, each discrepancy at most one. -/
theorem oddSmall_smooth (Q : Finset ℕ) (B : ℕ) (z Y x h δ : ℝ) (w : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 < q) (hh : 0 < h) (hδ : 0 < δ ∧ δ ≤ 1/2) :
    |oddWindowSum Q ((oddModuli z).filter (· < 128)) w (oddAxisCoeff B z Y) x h δ| ≤
      (∑ q ∈ Q, |w q|) * 64 := by
  unfold oddWindowSum
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro q hq
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ (oddModuli z).filter (· < 128), (1:ℝ) := by
      apply sum_le_sum
      intro d hd
      have q0 : (0:ℝ) < q := by exact_mod_cast hQ q hq
      have d0 : (0:ℝ) < d := by exact_mod_cast oddModuli_pos (mem_filter.mp hd).1
      rw [abs_mul]
      exact (mul_le_mul (oddMeanCoeff_abs_le ..)
        (smooth_error_abs x h (2*(q:ℝ)*d) (1/2) δ hh (by positivity) hδ)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ 64 := by
      simpa using (show (((oddModuli z).filter (· < 128)).card : ℝ) ≤ 64 by
        exact_mod_cast oddSmall_card z)

theorem oddWindowSum_eq_box (Q M : Finset ℕ) (w b : ℕ → ℝ) (x h δ : ℝ) :
    oddWindowSum Q M w b x h δ = boxLattice Q M w b x h 2 (1/2) δ := by
  simp only [oddWindowSum, boxLattice, mul_sum, mul_assoc]

/-- F-ROS, δ>0: one actual window. -/
theorem oddTree_smooth_of_boxes (r : BandRow) (n : ℕ) (j : OuterBlock) (lev cut : ℚ) (B : ℕ)
    (hn : 1 ≤ n) (hδ : 0 < (r.delta:ℝ)) (hδ2 : (r.delta:ℝ) ≤ 1/2)
    {ι : Type*} (I : Finset ι) (box : ι → FourierBox) (price : ι → ℕ → ℝ)
    (partition : ∀ F : ℕ → ℕ → ℝ, (∀ q d, oddAxisCoeff B (r.cut n cut) (r.cut n lev) d = 0 →
        F q d = 0) →
      (∑ q ∈ blockPrimes r n j,
        ∑ d ∈ (oddModuli (r.cut n cut)).filter (128 ≤ ·), F q d) =
      ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d)
    (freq : ∀ i ∈ I, FrequencyMajorant (box i).left (box i).right
      (fun q => |(r.kernel n).W - (r.kernel n).w q|)
      (fun d => |oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|)
      ((n:ℝ)^2/2) n (price i))
    (hsum : ∀ i ∈ I, Summable (fun k : ℕ =>
      price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*n) (r.delta*n)))
    (budget : (∑ q ∈ blockPrimes r n j, |(r.kernel n).W-(r.kernel n).w q|)*64 +
      ∑ i ∈ I, 2 * ∑' k : ℕ,
        price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*n) (r.delta*n) ≤
      r.unitMass n * j.oscillation) :
    (OuterKernel.oddTree lev cut B).paysOscillation r n j := by
  let Q := blockPrimes r n j
  let z := r.cut n cut
  let Y := r.cut n lev
  let w := fun q => (r.kernel n).W - (r.kernel n).w q
  let b := oddAxisCoeff B z Y
  let x := (n:ℝ)^2
  let δ : ℝ := r.delta
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < 2*n := by positivity
  change (∑ q ∈ Q, _) ≤ _
  rw [oddTree_block_eq r n j lev cut B, oddWindowSum_split]
  apply le_trans _ budget
  apply add_le_add ((le_abs_self _).trans (oddSmall_smooth Q B z Y x (2*n) δ w
    (fun q hq => blockPrimes_pos hq) h2 ⟨hδ, hδ2⟩))
  rw [oddWindowSum_eq_box]
  apply (le_abs_self _).trans
  have e1 : x/2 = (n:ℝ)^2/2 := rfl
  have e2 : (2*(n:ℝ))/2 = n := by ring
  have e3 : (1-δ)*(2*(n:ℝ))/2 = (1-δ)*n := by ring
  have e4 : δ*(2*(n:ℝ))/2 = δ*n := by ring
  have main := boxLattice_boxes Q ((oddModuli z).filter (128 ≤ ·)) w b x (2*n) 2 (1/2) δ
    (by norm_num) hδ (by linarith) h2 I box price partition
    (fun i hi => by simpa only [e1, e2] using freq i hi)
    (fun i hi => by simpa only [e3, e4] using hsum i hi)
  simpa only [e3, e4] using main

theorem squareRemainder_eq_box (r : BandRow) (n : ℕ) (j : OuterBlock) (rad cut share : ℚ) :
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    (∑ q ∈ blockPrimes r n j, (OuterKernel.square rad cut share).remainderAt r n q) =
      boxLattice (blockPrimes r n j) (lcmSupport S) (squareWeight r n share)
        (lcmCoeff S (selbergCoeff S)) ((n:ℝ)^2) (2*n) 1 0 r.delta := by
  simp only [OuterKernel.remainderAt, boxLattice, squareWeight, mul_sum, one_mul, mul_assoc]

/-- F-SQ, δ>0: one actual window, lcm layout of the original Selberg square. -/
theorem square_smooth_of_boxes (r : BandRow) (n : ℕ) (j : OuterBlock) (rad cut share : ℚ)
    (hn : 1 ≤ n) (hδ : 0 < (r.delta:ℝ)) (hδ1 : (r.delta:ℝ) ≤ 1)
    {ι : Type*} (I : Finset ι) (box : ι → FourierBox) (price : ι → ℕ → ℝ)
    (partition : ∀ F : ℕ → ℕ → ℝ,
      (∀ q m, lcmCoeff (gramSupport (r.cut n rad) (r.cut n cut))
        (selbergCoeff (gramSupport (r.cut n rad) (r.cut n cut))) m = 0 → F q m = 0) →
      (∑ q ∈ blockPrimes r n j, ∑ m ∈ lcmSupport (gramSupport (r.cut n rad) (r.cut n cut)),
        F q m) = ∑ i ∈ I, ∑ q ∈ (box i).left, ∑ m ∈ (box i).right, F q m)
    (freq : ∀ i ∈ I, FrequencyMajorant (box i).left (box i).right
      (fun q => |squareWeight r n share q|)
      (fun m => |lcmCoeff (gramSupport (r.cut n rad) (r.cut n cut))
        (selbergCoeff (gramSupport (r.cut n rad) (r.cut n cut))) m|)
      ((n:ℝ)^2) (2*n) (price i))
    (hsum : ∀ i ∈ I, Summable (fun k : ℕ =>
      price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*(2*n)) (r.delta*(2*n))))
    (budget : ∑ i ∈ I, 2 * ∑' k : ℕ,
        price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*(2*n)) (r.delta*(2*n)) ≤
      r.unitMass n * j.oscillation) :
    (OuterKernel.square rad cut share).paysOscillation r n j := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  change (∑ q ∈ blockPrimes r n j, _) ≤ _
  rw [squareRemainder_eq_box]
  apply (le_abs_self _).trans
  apply le_trans _ budget
  have main := boxLattice_boxes (blockPrimes r n j) _ (squareWeight r n share) _ ((n:ℝ)^2)
    (2*n) 1 0 r.delta one_pos hδ hδ1 (by positivity) I box price partition
    (fun i hi => by simpa only [div_one] using freq i hi)
    (fun i hi => by simpa only [div_one] using hsum i hi)
  simpa only [div_one] using main

/-! Row-level obligations left after the reduction: a box cover with uniform majorants and the
smooth scalar tariff on every legal window of the row. -/

def SmoothTreeBoxes (r : BandRow) (j : BlockJob) : Prop :=
  ∀ lev cut B, j.model = .oddTree lev cut B → OnRow r fun n =>
    ∃ (N : ℕ) (box : Fin N → FourierBox) (price : Fin N → ℕ → ℝ),
      (∀ F : ℕ → ℕ → ℝ, (∀ q d, oddAxisCoeff B (r.cut n cut) (r.cut n lev) d = 0 →
          F q d = 0) →
        (∑ q ∈ blockPrimes r n j.block,
          ∑ d ∈ (oddModuli (r.cut n cut)).filter (128 ≤ ·), F q d) =
        ∑ i, ∑ q ∈ (box i).left, ∑ d ∈ (box i).right, F q d) ∧
      (∀ i, FrequencyMajorant (box i).left (box i).right
        (fun q => |(r.kernel n).W - (r.kernel n).w q|)
        (fun d => |oddAxisCoeff B (r.cut n cut) (r.cut n lev) d|) ((n:ℝ)^2/2) n (price i)) ∧
      (∀ i, Summable (fun k : ℕ =>
        price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*n) (r.delta*n))) ∧
      (∑ q ∈ blockPrimes r n j.block, |(r.kernel n).W-(r.kernel n).w q|)*64 +
        ∑ i, 2 * ∑' k : ℕ,
          price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*n) (r.delta*n) ≤
        r.unitMass n * j.block.oscillation

def SmoothSquareBoxes (r : BandRow) (j : BlockJob) : Prop :=
  ∀ rad cut share, j.model = .square rad cut share → OnRow r fun n =>
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    ∃ (N : ℕ) (box : Fin N → FourierBox) (price : Fin N → ℕ → ℝ),
      (∀ F : ℕ → ℕ → ℝ, (∀ q m, lcmCoeff S (selbergCoeff S) m = 0 → F q m = 0) →
        (∑ q ∈ blockPrimes r n j.block, ∑ m ∈ lcmSupport S, F q m) =
        ∑ i, ∑ q ∈ (box i).left, ∑ m ∈ (box i).right, F q m) ∧
      (∀ i, FrequencyMajorant (box i).left (box i).right (fun q => |squareWeight r n share q|)
        (fun m => |lcmCoeff S (selbergCoeff S) m|) ((n:ℝ)^2) (2*n) (price i)) ∧
      (∀ i, Summable (fun k : ℕ =>
        price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*(2*n)) (r.delta*(2*n)))) ∧
      ∑ i, 2 * ∑' k : ℕ,
          price i (k+1) * smoothPrice (box i) (k+1) ((1-r.delta)*(2*n)) (r.delta*(2*n)) ≤
        r.unitMass n * j.block.oscillation

theorem treeOsc_of_smoothBoxes (r : BandRow) (j : BlockJob) (lev cut : ℚ) (B : ℕ)
    (model : j.model = .oddTree lev cut B)
    (hδ : 0 < r.delta) (hδ2 : r.delta ≤ 1/2) (h : SmoothTreeBoxes r j) : OscillationJob r j := by
  intro n hn hc
  obtain ⟨N, box, price, part, freq, summ, budget⟩ := h lev cut B model n hn hc
  rw [model]
  exact oddTree_smooth_of_boxes r n j.block lev cut B hn (by exact_mod_cast hδ)
    (by have h := (Rat.cast_le (K:=ℝ)).mpr hδ2; push_cast at h; exact h) univ box price part (fun i _ => freq i) (fun i _ => summ i) budget

theorem squareOsc_of_smoothBoxes (r : BandRow) (j : BlockJob) (rad cut share : ℚ)
    (model : j.model = .square rad cut share)
    (hδ : 0 < r.delta) (hδ1 : r.delta ≤ 1) (h : SmoothSquareBoxes r j) : OscillationJob r j := by
  intro n hn hc
  obtain ⟨N, box, price, part, freq, summ, budget⟩ := h rad cut share model n hn hc
  rw [model]
  exact square_smooth_of_boxes r n j.block rad cut share hn (by exact_mod_cast hδ)
    (by exact_mod_cast hδ1) univ box price part (fun i _ => freq i) (fun i _ => summ i) budget

#print axioms oddTree_smooth_of_boxes
#print axioms square_smooth_of_boxes
#print axioms treeOsc_of_smoothBoxes
#print axioms squareOsc_of_smoothBoxes
end
end LegendreP2.Proofs.Q6
