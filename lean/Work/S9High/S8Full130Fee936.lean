import S9High.Substep
import PrimeUnits
import LowPlan130
namespace ClosedCusp.S8Full130Fee936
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
private def q0 : ResidualQuote := ⟨⟨7349196, 194, 85684761/5000000, 19762627/1250000, 158101013/10000000, 0, 524288/524287, 6012535020923341739222108438980320754268798939155205472025296460231543371658622958010727357271993627/312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 7349196, 158101013/10000000, 19762627/1250000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
  ⟨524288, 7349196, 131697963/10000000, 19762627/1250000, ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩⟩]
private def q1 : ResidualQuote := ⟨⟨9890721, 214, 174339991/10000000, 80535539/5000000, 6442843/400000, 0, 524288/524287, 106226139175944653828584774613447822225269951996016773956556249148697635322122566855226602600935917883/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 9890721, 6442843/400000, 80535539/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
  ⟨524288, 9890721, 131697963/10000000, 80535539/5000000, ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩⟩]
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Low130.row Low130.job (priorityStep (12529290000000000000000013/24720000000000000000000000) (56677350000000000000000059/111240000000000000000000000) 1837634149269000000 5374445000000 5228160141000000) :=
  S8FlexTree.priceJob pe _ _ _ 135 certificate rfl rfl (by decide +kernel) degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.S8Full130Fee936
