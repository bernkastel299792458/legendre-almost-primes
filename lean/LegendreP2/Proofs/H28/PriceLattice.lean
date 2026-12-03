import LegendreP2.Proofs.G15.Price
import LegendreP2.Proofs.G28.SquareCells

/-! S7 EXTENSION_PROOF §IV, P-ABS. On a hard integer window each
lattice error has absolute value at most one. The G15 wheel moment
then prices the unsigned square directly on the original support. -/
namespace LegendreP2.Proofs.H28
open LegendreP2.Skeleton LegendreP2.Proofs.G28 Finset
noncomputable section

theorem hardLatticeError_le_one (x h d shift : ℝ) :
    |latticeError x h d shift 0| ≤ 1 := by
  simp only [latticeError, ite_true]
  apply abs_le.mpr
  constructor <;> linarith only [Int.fract_nonneg (x/d+shift),
    Int.fract_lt_one (x/d+shift), Int.fract_nonneg ((x+h)/d+shift),
    Int.fract_lt_one ((x+h)/d+shift)]

theorem hardSquareMoment (r : BandRow) (hard : r.delta = 0) (n q : ℕ)
    (rad cut : ℚ) (hr : 1 < r.cut n rad) :
    let R := r.cut n rad
    let C := r.cut n cut
    let S := gramSupport R C
    (gram S)^2 * |(OuterKernel.square rad cut 1).remainderAt r n q| ≤
      ((r.kernel n).W-(r.kernel n).w q) *
        (G15.wheelPrice ⌈R⌉₊ ⌈C⌉₊ 0 : ℝ) := by
  dsimp only
  let R := r.cut n rad
  let C := r.cut n cut
  let S := gramSupport R C
  let w := (r.kernel n).W-(r.kernel n).w q
  let E := fun m : ℕ => latticeError ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0 (r.delta:ℝ)
  have hw : 0 ≤ w := sub_nonneg.mpr (min_le_left _ _)
  have e (m : ℕ) : |E m| ≤ 1 := by simpa [E, hard] using
    (hardLatticeError_le_one ((n:ℝ)^2) (2*n) ((q:ℝ)*m) 0)
  have individual (m : ℕ) : |lcmCoeff S (selbergCoeff S) m * E m| ≤
      |lcmCoeff S (selbergCoeff S) m| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (e m) (abs_nonneg (lcmCoeff S (selbergCoeff S) m))
  have summed := (abs_sum_le_sum_abs (fun m => lcmCoeff S (selbergCoeff S) m*E m)
    (lcmSupport S)).trans (sum_le_sum (fun m _ => individual m))
  have moment := G15.signed_moments_price R C hr 0 (by decide)
  simp only [pow_zero,one_mul] at moment
  change (gram S)^2 * |w * (↑(1:ℚ):ℝ) * (∑ m ∈ lcmSupport S, _ * E m)| ≤ _
  rw [Rat.cast_one, mul_one, abs_mul, abs_of_nonneg hw, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left summed (sq_nonneg _)).trans moment) hw

/-- Reduce an absolute cell to its actual Gram/mark tariff and an
additional normalized moment budget. The comparison uses the unsigned
square on each individual prime and the frozen pointwise height. -/
theorem absoluteCell_of_tariff (sq : SelbergAPI) (r : BandRow) (j : BlockJob)
    (s : AbelStep) (rad cut : ℚ) (fee : ℚ)
    (point : j.model = .pointwise)
    (ok : squareCellOK r s rad cut = true)
    (hard : r.delta = 0)
    (valid : OnRow r (fun n => (r.kernel n).Valid))
    (tariff : SquareTariff r {s with height := s.height-fee} rad cut)
    (moment : OnRow r fun n => ∀ q ∈ LegendreInputs.primesLT (r.cut n s.hi),
      r.cut n s.lo ≤ (q : ℝ) →
      |(OuterKernel.square rad cut 1).remainderAt r n q| ≤ r.unitMass n*fee/q) :
    PrimeHeightJob r j s := by
  let copy : BlockJob := {j with model := .square rad cut 1}
  have hδ : 0 ≤ (r.delta:ℝ) ∧ (r.delta:ℝ) ≤ 1/2 := by rw [hard]; norm_num
  have h := squareCell_price sq r copy {s with height := s.height-fee} rad cut rfl ok valid hδ tariff
  intro n hn hc q hq hl
  have a := h n hn hc q hq hl
  change outerCharge r n q ≤ r.unitMass n * ((s.height-fee : ℚ):ℝ)/q +
    (OuterKernel.square rad cut 1).remainderAt r n q at a
  have b := (le_abs_self _).trans (moment n hn hc q hq hl)
  rw [point]
  change outerCharge r n q ≤ r.unitMass n * s.height/q + 0
  rw [Rat.cast_sub] at a
  calc
    _ ≤ _ := a
    _ ≤ r.unitMass n*((s.height:ℝ)-fee)/q + r.unitMass n*fee/q := add_le_add_right b _
    _ = r.unitMass n*(s.height:ℝ)/q + 0 := by ring

#print axioms hardLatticeError_le_one
#print axioms hardSquareMoment
#print axioms absoluteCell_of_tariff
end
end LegendreP2.Proofs.H28
