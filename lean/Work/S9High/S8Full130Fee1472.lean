import S9High.Substep
import PrimeUnits
import LowPlan130
namespace ClosedCusp.S8Full130Fee1472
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
private def q0 : ResidualQuote := ⟨⟨18702, 26, 11165627/1000000, 98363859/10000000, 6147741/625000, 0, 524288/524287, 7209185061846180749331395010252872927904649367767868258006662004471981346617695527793087156029565044403791/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 18702, 6147741/625000, 98363859/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
def certificate : S8FlexTree.Tree := (.leaf base0 q0 s0)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Low130.row Low130.job (priorityStep (19045830000000000000000023/27810000000000000000000000) (30591546000000000000000037/44496000000000000000000000) 1757777219971000000 2178567000000 3871887116000000) :=
  S8FlexTree.priceJob pe _ _ _ 135 certificate rfl rfl (by decide +kernel) degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.S8Full130Fee1472
