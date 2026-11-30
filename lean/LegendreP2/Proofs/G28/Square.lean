import LegendreP2.Skeleton.BandsTasks

/-! S5 LEDGER_S5 §1 and S7 JOINT_PROOF §I. Expand the square on the
actual quotient m/q, including q dividing an inner modulus. The same
signed error, with its sign intact, then appears in the frozen outer model.
The only project inputs to the expansion are the specified fields of G6. -/

namespace LegendreP2.Proofs.G28
open LegendreP2.Skeleton Finset
noncomputable section

def quotientTotal (r : BandRow) (n q : ℕ) (f : ℕ → ℝ) : ℝ :=
  weightedTotal n r.delta (fun m => if q ∣ m then f (m / q) else 0)

private theorem total_sum {ι : Type*} (n : ℕ) (δ : ℝ) (S : Finset ι) (f : ι → ℕ → ℝ) :
    weightedTotal n δ (fun m => ∑ i ∈ S, f i m) = ∑ i ∈ S, weightedTotal n δ (f i) := by
  simp only [weightedTotal, Finset.mul_sum]
  exact Finset.sum_comm

private theorem total_mul (n : ℕ) (δ c : ℝ) (f : ℕ → ℝ) :
    weightedTotal n δ (fun m => c * f m) = c * weightedTotal n δ f := by
  simp only [weightedTotal, Finset.mul_sum, mul_left_comm (windowWeight n δ _) c]

private theorem eval_divisor_square (S : Finset ℕ) (w : ℕ → ℝ) (m q : ℕ) :
    (if q ∣ m then (divisorPoly S w (m / q))^2 else 0) =
      ∑ i ∈ S, ∑ j ∈ S, (w i * w j) * (if q * Nat.lcm i j ∣ m then 1 else 0) := by
  classical
  by_cases hq : q ∣ m
  · rw [ite_eq_left hq, divisorPoly, pow_two, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hm : q * Nat.lcm i j ∣ m ↔ i ∣ m / q ∧ j ∣ m / q := by
      rw [← Nat.dvd_div_iff_mul_dvd hq, Nat.lcm_dvd_iff]
    by_cases hi : i ∣ m / q <;> by_cases hj : j ∣ m / q <;> simp [hm, hi, hj]
  · have no (d : ℕ) : ¬ q*d ∣ m := fun h => hq (dvd_trans (dvd_mul_right q d) h)
    simp [hq, no]

private theorem divClosed_gramSupport {R C : ℝ} (hR : 1 < R) :
    divClosed (gramSupport R C) := by
  classical
  have mem (d : ℕ) : d ∈ gramSupport R C ↔ (d : ℝ) < R ∧
      0 < d ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < C := by
    simp [gramSupport, Nat.lt_ceil]
  refine ⟨(mem 1).mpr (by simpa using hR), ?_, ?_⟩
  · intro d hd
    exact ⟨((mem d).mp hd).2.1, ((mem d).mp hd).2.2.1⟩
  · intro d hd e he
    obtain ⟨hlt, hdpos, hsf, hcut⟩ := (mem d).mp hd
    have hep := Nat.pos_of_dvd_of_pos he hdpos
    exact (mem e).mpr ⟨lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hdpos he) hlt,
      hep, hsf.squarefree_of_dvd he, fun p hp => hcut p
        ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors
          (dvd_trans (Nat.dvd_of_mem_primeFactors hp) he) hdpos.ne')⟩

/-- Exact weighted mass of a Selberg square at a single outer prime.
No estimate of the absolute value of the error is used. -/
theorem quotientSquare_eq (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (S : Finset ℕ)
    (hS : divClosed S) (hn : 0 < n) (hq : 0 < q) (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2) :
    quotientTotal r n q (fun b => (divisorPoly S (selbergCoeff S) b)^2) =
      ((1-(r.delta : ℝ))*(2*n)/q) * (1/gram S) +
      ∑ m ∈ lcmSupport S, lcmCoeff S (selbergCoeff S) m *
        latticeError ((n : ℝ)^2) (2*n) ((q : ℝ)*m) 0 r.delta := by
  classical
  let w := selbergCoeff S
  let mass := (1-(r.delta : ℝ))*(2*n)
  let err := fun m : ℕ => latticeError ((n : ℝ)^2) (2*n) ((q : ℝ)*m) 0 r.delta
  have hres (d : ℕ) (hd : 0 < d) :
      weightedTotal n r.delta (fun m => if q*d ∣ m then 1 else 0) = mass/(q*d) + err d := by
    simpa [Nat.dvd_iff_mod_eq_zero, mass, err] using
      sq.residue n (q*d) 0 r.delta hn (Nat.mul_pos hq hd) (Nat.mul_pos hq hd) hδ
  unfold quotientTotal
  simp_rw [eval_divisor_square, total_sum, total_mul]
  change (∑ i ∈ S, ∑ j ∈ S, w i * w j *
    weightedTotal n r.delta (fun m => if q * Nat.lcm i j ∣ m then 1 else 0)) = _
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ((mass/q) * (w i * w j / Nat.lcm i j) +
        w i * w j * err (Nat.lcm i j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hres _ (Nat.lcm_pos (hS.2.1 i hi).1 (hS.2.1 j hj).1)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (mass/q) * gramForm S w w + ∑ m ∈ lcmSupport S, lcmCoeff S w m * err m := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sq.lcm S w err, gramForm]
    _ = _ := by rw [(sq.optimal S hS).2.2.1]

/-- The portion of a square left after removing exactly the Fourier
share. This identity applies to share 1 and to the three S8 mixed blocks. -/
theorem square_main_and_remainder (sq : SelbergAPI) (r : BandRow) (n q : ℕ)
    (rad cut share : ℚ) (hn : 0 < n) (hq : 0 < q) (hR : 1 < r.cut n rad)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2) :
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    let coeff := ((r.kernel n).W - (r.kernel n).w q) * (share : ℝ)
    coeff * quotientTotal r n q (fun b => (divisorPoly S (selbergCoeff S) b)^2) =
      coeff * (((1-(r.delta : ℝ))*(2*n)/q) * (1/gram S)) +
        (OuterKernel.square rad cut share).remainderAt r n q := by
  dsimp only
  rw [quotientSquare_eq sq _ _ _ _ (divClosed_gramSupport hR) hn hq hδ, mul_add]
  rfl

/-- Unpaid singleton terms after the primary square, on the original quotient. -/
def remainingMarks (k : Skeleton.Greaves) (q : ℕ) (S : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ p ∈ primeBand b k.z (k.cut q), max 0 (k.w p -
    (k.W - k.w q) * (1 + (if p ∈ S then selbergCoeff S p else 0))^2) *
      siftIndicator (b/p) q

/-- For a whole primary square the only remaining numerical work at q is
the main Gram price and the genuine unpaid marks. The signed remainder
already has exactly the coefficient used in the whole-block Fourier job. -/
theorem outerCharge_square (sq : SelbergAPI) (r : BandRow) (n q : ℕ) (rad cut : ℚ)
    (hn : 0 < n) (hk : (r.kernel n).Valid)
    (hq : q.Prime ∧ (r.kernel n).z ≤ q ∧ (q : ℝ) < (r.kernel n).y)
    (hR : 1 < r.cut n rad) (hC : 0 < r.cut n cut ∧ r.cut n cut ≤ (r.kernel n).cut q)
    (hδ : 0 ≤ (r.delta : ℝ) ∧ (r.delta : ℝ) ≤ 1/2) :
    let k := r.kernel n
    let S := gramSupport (r.cut n rad) (r.cut n cut)
    outerCharge r n q ≤ (k.W-k.w q) * (((1-(r.delta : ℝ))*(2*n)/q) * (1/gram S)) +
      quotientTotal r n q (remainingMarks k q S) + (OuterKernel.square rad cut 1).remainderAt r n q := by
  let k := r.kernel n
  let S := gramSupport (r.cut n rad) (r.cut n cut)
  let c := k.W - k.w q
  let poly := fun b => (divisorPoly S (selbergCoeff S) b)^2
  have major : outerCharge r n q ≤ c * quotientTotal r n q poly +
      quotientTotal r n q (remainingMarks k q S) := by
    unfold outerCharge quotientTotal weightedTotal
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    by_cases hd : q ∣ m
    · simp only [ite_eq_left hd]
      have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioo.mp hm).1
      have h := sq.singleton k hk q (m/q) (Nat.div_pos (Nat.le_of_dvd hmpos hd) hq.1.pos)
        hq (r.cut n rad) (r.cut n cut) c hR hC le_rfl
      have hw : 0 ≤ windowWeight n r.delta m := by
        simp only [windowWeight, ite_eq_left hm]
        split <;> positivity
      simpa only [remainingMarks, mul_add, mul_left_comm (windowWeight n r.delta m) c]
        using mul_le_mul_of_nonneg_left h hw
    · simp [hd]
  have e := square_main_and_remainder sq r n q rad cut 1 hn hq.1.pos hR hδ
  simp only [Rat.cast_one, mul_one] at e
  dsimp only
  change outerCharge r n q ≤ c * _ + quotientTotal r n q (remainingMarks k q S) + _
  change c * quotientTotal r n q poly = _ at e
  rw [e] at major
  exact major.trans_eq (add_right_comm _ _ _)

#print axioms quotientSquare_eq
#print axioms square_main_and_remainder
#print axioms outerCharge_square

end
end LegendreP2.Proofs.G28
