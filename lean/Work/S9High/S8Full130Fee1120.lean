import S9High.Substep
import PrimeUnits
import LowPlan130
namespace ClosedCusp.S8Full130Fee1120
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
private def q0 : ResidualQuote := ⟨⟨950313, 98, 75442057/5000000, 34411367/2500000, 27529093/2000000, 0, 524288/524287, 11506776373463528392702554878457782363550375773082294297169036021220700834223215924737894732592135592047/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 950313, 27529093/2000000, 34411367/2500000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
  ⟨524288, 950313, 131697963/10000000, 34411367/2500000, ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩⟩]
private def q1 : ResidualQuote := ⟨⟨1229619, 107, 153477411/10000000, 140222151/10000000, 35055537/2500000, 0, 524288/524287, 3436494640404163619066199605346774202941691172547732935724713678485964825750265565881776377528943234733/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 1229619, 35055537/2500000, 140222151/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
  ⟨524288, 1229619, 131697963/10000000, 140222151/10000000, ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩⟩]
def certificate : S8FlexTree.Tree := (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Low130.row Low130.job (priorityStep (6317934000000000000000007/11124000000000000000000000) (42316590000000000000000047/74160000000000000000000000) 1810132018418000000 3819665000000 4666966996000000) :=
  S8FlexTree.priceJob pe _ _ _ 135 certificate rfl rfl (by decide +kernel) degree
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms paid
end ClosedCusp.S8Full130Fee1120
