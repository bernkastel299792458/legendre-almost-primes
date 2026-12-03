import S9High.Substep
import PrimeUnits
import LowPlan130
namespace ClosedCusp.S8Full130Fee1248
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
private def q0 : ResidualQuote := ⟨⟨229017, 61, 136499767/10000000, 123415517/10000000, 61707757/5000000, 0, 524288/524287, 39626064181443251470213046316900644109387770790155543457843086536003487458538425261215397401210573225153/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 229017, 61707757/5000000, 123415517/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨288328, 66, 3470091/250000, 125718541/10000000, 62859269/5000000, 0, 524288/524287, 125000604960405177305563544158392367711902360118926000283920750897339751832869181944968265001463288263969/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 288328, 62859269/5000000, 125718541/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Low130.row Low130.job (priorityStep (11318010000000000000000013/18540000000000000000000000) (136407210000000000000000157/222480000000000000000000000) 1788176774250000000 3076002000000 4342691284000000) :=
  S8FlexTree.priceJob pe _ _ _ 135 certificate rfl rfl (by decide +kernel) degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.S8Full130Fee1248
