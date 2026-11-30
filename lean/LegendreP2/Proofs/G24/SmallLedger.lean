import LegendreP2.Proofs.G24.SmallPrimeCharge
import LegendreP2.Proofs.G24.CofactorSegments
import LegendreP2.Proofs.G24.TagPaymentDefs

/-! S9 PROOF §6. Add the two integer charges on each segment and compare
their total with the normalized cap of the frozen low row. -/
namespace LegendreP2.Proofs.G24
open LegendreP2.Skeleton Finset

def smallUnits (c : TagCell) (r : BandRow) (i : ℕ) : ℕ :=
  primeUnits c r i + cofactorUnits c r i

private theorem primeUnits_zero (c : TagCell) (r : BandRow) (i : ℕ)
    (h : c.T < smallPrimeQuery i) : primeUnits c r i = 0 := by
  simp [primeUnits, primeSegmentCost, not_le_of_gt h]

theorem smallUnits_sum_cut (c : TagCell) (r : BandRow) (K : ℕ) (hK : K ≤ smallPrimeLastIndex)
    (hp : c.T < smallPrimeQuery K) (hj : c.last < smallPrimeQuery K) :
    ∑ i ∈ range smallPrimeLastIndex, smallUnits c r i = ∑ i ∈ range K, smallUnits c r i := by
  symm
  apply sum_subset (range_mono hK)
  intro i hi hni
  have hki : K ≤ i := by simpa using hni
  have hq := smallPrimeQuery_mono (show K ∈ Set.Iic smallPrimeLastIndex from hK)
    (show i ∈ Set.Iic smallPrimeLastIndex from (mem_range.mp hi).le) hki
  rw [smallUnits,primeUnits_zero c r _ (hp.trans_le hq),cofactorUnits_zero c r _ (hj.trans_le hq)]
  rfl

theorem TagCell.paid_of_smallUnits (c : TagCell) (r : BandRow) (b : ℚ) (K : ℕ)
    (hM : c.M=2310) (hlo : 0 < r.tau*c.lo) (hhi : 0 ≤ r.tau*c.hi)
    (hK : K ≤ smallPrimeLastIndex) (hp : c.T < smallPrimeQuery K)
    (hj : c.last < smallPrimeQuery K) (hcube : c.last < (c.cut+1)^3)
    (hsum : (((∑ i ∈ range K, smallUnits c r i : ℕ) : ℚ)/1048576) * (r.tau*c.hi) ≤
      (1-r.delta)*(2*(c.minN:ℚ))*b) : c.Paid r b := by
  have hq := smallPrimeQuery_mono (show K ∈ Set.Iic smallPrimeLastIndex from hK)
    (Set.mem_Iic.mpr (Nat.le_refl smallPrimeLastIndex)) hK
  have a := c.prime_le_segments r hM hlo (hp.trans_le hq)
  have d := c.quotient_le_segments r hlo hcube (hj.trans_le hq)
  have both := add_le_add a d
  rw [← add_div, ← Nat.cast_add, ← sum_add_distrib] at both
  change _ ≤ (((∑ i ∈ range smallPrimeLastIndex, smallUnits c r i : ℕ):ℚ)/1048576) at both
  rw [smallUnits_sum_cut c r K hK hp hj] at both
  unfold TagCell.Paid TagCell.charge
  simp only [hM, show ¬(2310:ℕ)=30 by decide, false_and, ite_false]
  exact (mul_le_mul_of_nonneg_right both hhi).trans hsum

end LegendreP2.Proofs.G24
