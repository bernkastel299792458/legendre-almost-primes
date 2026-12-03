import S9High.FlexTree
namespace LegendreP2.Proofs.S8FlexTree
open LegendreP2.Skeleton G25
set_option maxHeartbeats 0

/-- A single physical quote works for every narrower step whose height covers its price. -/
def encompasses (box target : AbelStep) : Bool :=
  decide (box.lo ≤ target.lo ∧ target.hi ≤ box.hi ∧ box.height ≤ target.height)

theorem price_substep (r : BandRow) (j : BlockJob) (box target : AbelStep)
    (admissible : r.Admissible) (degree : r.DegreeOK) (h : encompasses box target = true)
    (paid : PrimeHeightJob r j box) : PrimeHeightJob r j target := by
  intro n hn hc q prime lower
  have geo := G21.band_geometry r n hn hc admissible degree
  obtain ⟨lo,hi,price⟩ := of_decide_eq_true h
  have lower' : r.cut n box.lo ≤ r.cut n target.lo :=
    Real.rpow_le_rpow_of_exponent_le geo.1.base.le (Rat.cast_le.mpr lo)
  have upper' : r.cut n target.hi ≤ r.cut n box.hi :=
    Real.rpow_le_rpow_of_exponent_le geo.1.base.le (Rat.cast_le.mpr hi)
  have p := G22.mem_primesLT_iff.mp prime
  have cost := paid n hn hc q (G22.mem_primesLT_iff.mpr ⟨p.1,p.2.trans_le upper'⟩) (lower'.trans lower)
  exact cost.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr price) geo.2.2.le) (Nat.cast_nonneg _)) le_rfl)

#print axioms price_substep
end LegendreP2.Proofs.S8FlexTree
