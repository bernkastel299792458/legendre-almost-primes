import S9High.FlexTree
import S8.S8RawGeometry
import S9High.S8Full145Data
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ClosedCusp.S8Batch145.Fee1824
private def q0 : ResidualQuote := ⟨⟨732, 9, 396467/50000, 65957807/10000000, 16489451/2500000, 0, 524288/524287, 4993597240036527188352507849517371731388544669358758818692027171651220600692730322321944048398250882389638099/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 732, 16489451/2500000, 65957807/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
def certificate : S8FlexTree.Tree := (.leaf base0 q0 s0)

theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 3) (S8RowBasis.point (S8RowBasis.rowAt 3)) (priorityStep (14864550000000000000000019/18540000000000000000000000) (178965690000000000000000229/222480000000000000000000000) 1596666818490000000 978516000000 3308278194000000) :=
  S8FlexTree.priceJob pe _ _ _ 149 certificate rfl rfl (S8RowBasis.geometry 3).1 (S8RowBasis.geometry 3).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Batch145.Fee1824
namespace ClosedCusp.S8Batch145.Fee1832
private def q0 : ResidualQuote := ⟨⟨666, 8, 39182333/5000000, 32506449/5000000, 13002579/2000000, 0, 524288/524287, 2435772785392044000549434951302776328993977932022331174817633273361505981895209458954110712012716329200842181/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 666, 13002579/2000000, 32506449/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
def certificate : S8FlexTree.Tree := (.leaf base0 q0 s0)

theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob (S8RowBasis.rowAt 3) (S8RowBasis.point (S8RowBasis.rowAt 3)) (priorityStep (178965690000000000000000229/222480000000000000000000000) (17955678000000000000000023/22248000000000000000000000) 1594602336718000000 968852000000 3297369568000000) :=
  S8FlexTree.priceJob pe _ _ _ 149 certificate rfl rfl (S8RowBasis.geometry 3).1 (S8RowBasis.geometry 3).2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.S8Batch145.Fee1832
namespace ClosedCusp.S8Batch145
open S8Full145
theorem paidfront1824 (pe : LegendreInputs.PrimeEstimates) (s : AbelStep) (hs : s∈front1824) : PrimeHeightJob row job s := by
  simp only [front1824,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | hs
  · exact Fee1824.paid pe
  subst s
  exact Fee1832.paid pe

#print axioms paidfront1824
end ClosedCusp.S8Batch145
