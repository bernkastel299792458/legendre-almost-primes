import FlexWindowJoin
import S8.RealRows.ActualS8Row247
import S8.S8RawGeometry
import S9High.FlexTree

section
namespace ClosedCusp.DyadicPure247J72K0End3PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 39270960338514485863323665744093667655022092903370037065767243292802942381787115015799633283551949646587909/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 373678355756825719158226856610088060921835887734660848904614114736798505335165796551907429690048892016065541/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 355569388569749557407322345399778895387527704578832894215196225445986771528559563290639702172355521465795461/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5959, 18, 100237109/10000000, 86926581/10000000, 43463289/5000000, 0, 524288/524287, 338338006844957998648146703943044961441539551041225513083417641145773896241108687172435264578817381605234877/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5959, 43463289/5000000, 86926581/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (200431330833333333333333675569/240622720000000000000000416000) (1001/1200) 1545076339102000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job72 (priorityStep (200431330833333333333333675569/240622720000000000000000416000) (1001/1200) 1545076339102000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J72K0End3PureD2
end

section
namespace ClosedCusp.DyadicPure247J72K4End7PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 28818907835958304594696317164971493199719736310518483520117512783336046852824365637294307997755875502157813/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 27435675548456668073719717385755455103216872508620598239256019611046671986548972196334743962850556371261239/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 417901356753565292287188190268547755185062986896856648765401562225244631142507358349395655364963912249347629/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨5417, 17, 3971589/400000, 5373311/625000, 85972973/10000000, 0, 524288/524287, 79568636677097750836685805426062268537415224158426770164674309265858007967896757971742496589406809663781979/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 5417, 85972973/10000000, 5373311/625000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (1001/1200) (401/480) 1541682576150000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job72 (priorityStep (1001/1200) (401/480) 1541682576150000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J72K4End7PureD2
end

section
namespace ClosedCusp.DyadicPure247J72K8End11PureD2
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25 K2.PhaseSquareA S8FlexTree
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option Elab.async false
private def q0 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 541406517881839532831562047883469831125014625169420567115359498120145680060862223706392191402352579528224111/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base0 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s0 : List S9Harmonic.FlexSlab := [
]
private def q1 : ResidualQuote := ⟨⟨4477, 16, 6086941/625000, 42033543/5000000, 84067083/10000000, 0, 524288/524287, 103134349628879774153172957687088422319928113173801463567510680095430861209334162511036707837851873785443209/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4477, 84067083/10000000, 42033543/5000000, 0⟩
private def base1 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s1 : List S9Harmonic.FlexSlab := [
]
private def q2 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 245580116835918908801920653747316354473503148554416901833581246934887153575955291716050356480166698070202957/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base2 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s2 : List S9Harmonic.FlexSlab := [
]
private def q3 : ResidualQuote := ⟨⟨4925, 17, 98355291/10000000, 85020797/10000000, 42510397/5000000, 0, 524288/524287, 467813829259892948801746741329638058323631106026172401793618520589031570757157548958980069620978490104371829/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩, 84, 4925, 42510397/5000000, 85020797/10000000, 0⟩
private def base3 : SecondaryGram.Quote := ⟨5000, 5000, 8517193/1000000, 85171933/10000000, 8517193/1000000, 9792193/1000000⟩
private def s3 : List S9Harmonic.FlexSlab := [
]
private abbrev row := ActualS8Row247.row
def certificate : S8FlexTree.Tree := (.split (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)))
private def physicalStep : AbelStep := (priorityStep (401/480) (251/300) 1537560873630000000 0 0)
private theorem leafCheck0 : S8FlexTree.check base0 q0 s0 (H25.restrictWindow row 247 (991/4)) (991/4) physicalStep = true := by decide +kernel
private theorem leafCheck1 : S8FlexTree.check base1 q1 s1 (H25.restrictWindow row (991/4) (497/2)) (497/2) physicalStep = true := by decide +kernel
private theorem leafCheck2 : S8FlexTree.check base2 q2 s2 (H25.restrictWindow row (497/2) (997/4)) (997/4) physicalStep = true := by decide +kernel
private theorem leafCheck3 : S8FlexTree.check base3 q3 s3 (H25.restrictWindow row (997/4) 250) 250 physicalStep = true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job72 (priorityStep (401/480) (251/300) 1537560873630000000 0 0) :=
  S8FlexTree.priceJob pe _ _ _ 250 certificate rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) (by
      change S8FlexTree.treeCheck4 certificate (H25.restrictWindow row 247 250) 250 physicalStep=true
      exact (S8FlexTree.windowNode row 247 (497/2) 250 physicalStep (.split (.leaf base0 q0 s0) (.leaf base1 q1 s1)) (.split (.leaf base2 q2 s2) (.leaf base3 q3 s3)) (by decide +kernel) (S8FlexTree.windowNode row 247 (991/4) (497/2) physicalStep (.leaf base0 q0 s0) (.leaf base1 q1 s1) (by decide +kernel) leafCheck0 leafCheck1) (S8FlexTree.windowNode row (497/2) (997/4) 250 physicalStep (.leaf base2 q2 s2) (.leaf base3 q3 s3) (by decide +kernel) leafCheck2 leafCheck3)))
#print axioms paid
end ClosedCusp.DyadicPure247J72K8End11PureD2
end
