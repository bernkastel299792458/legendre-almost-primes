import S9High.Substep
import PrimeUnits
import LowPlan130
namespace ClosedCusp.S8Full130Fee1296
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private abbrev row := Low130.row
private theorem degree : row.DegreeOK := by

  have test : row.DegreeTest 64 := by decide +kernel
  obtain ⟨he, hl, ht⟩ := test
  have hE := G01.expLowerSum_sound (row.lo/2) 64 (by positivity)
  have hT : (2 : ℝ) < (row.eps : ℝ) * row.lo * (expLowerSum (row.lo/2) 64 : ℝ) := by exact_mod_cast ht
  push_cast at hE
  have hP : (0 : ℝ) ≤ (row.eps : ℝ) * row.lo := by positivity
  unfold BandRow.DegreeOK
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr (hT.trans_le (mul_le_mul_of_nonneg_left hE hP))
private def q0 : ResidualQuote := ⟨⟨134313, 51, 1311613/100000, 118079283/10000000, 1475991/125000, 0, 524288/524287, 288018194462741944076172596739287680027362451879191229821817271393531355949579449730144749977817208592027/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 134313, 1475991/125000, 118079283/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨167371, 55, 133362669/10000000, 120279683/10000000, 187937/15625, 0, 524288/524287, 74191564387201197818718949605051796116431042673976516156575769724304206880692065135591501721369009760401/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 167371, 187937/15625, 120279683/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Low130.row Low130.job (priorityStep (2580790000000000000000003/4120000000000000000000000) (139953750000000000000000163/222480000000000000000000000) 1777862149736000000 2847091000000 4232410790000000) :=
  S8FlexTree.priceJob pe _ _ _ 135 certificate rfl rfl (by decide +kernel) degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.S8Full130Fee1296
