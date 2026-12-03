import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ4K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171/800),(43/200),(474617949523/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7080000000000000000,5,2015,(-11/4)⟩,(133/1024),⟨562949953421312,2012,0,0,0,(339562775230133/25000000000000)⟩,0,246345288370,(131149999/5000000),(262300001/10000000),(275310709/50000000)⟩) (.leaf ⟨⟨7430000000000000000,5,2031,(-11/4)⟩,(8517/65536),⟨562949953421312,2030,0,0,0,(1360258081278809/100000000000000)⟩,0,251321793304,(131249999/5000000),(262500001/10000000),(551819701/100000000)⟩)) (.split (.leaf ⟨⟨7800000000000000000,5,2048,(-11/4)⟩,(2129/16384),⟨562949953421312,2040,0,0,0,(680461445183139/50000000000000)⟩,0,258975681392,(131399999/5000000),(262800001/10000000),(110459783/20000000)⟩) (.leaf ⟨⟨8190000000000000000,5,2064,(-11/4)⟩,(8515/65536),⟨562949953421312,2064,0,0,0,(170279977161319/12500000000000)⟩,0,266862665074,(131549999/5000000),(263100001/10000000),(552778143/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K32End35D2

namespace ClosedCusp.Dyadic236PriceJ4K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/200),(173/800),(472099076097/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨8420000000000000000,5,2015,(-5/2)⟩,(8641/65536),⟨562949953421312,2012,0,0,0,(339562775230133/25000000000000)⟩,0,286212391563,(131899999/5000000),(263800001/10000000),(549240479/100000000)⟩) (.leaf ⟨⟨8840000000000000000,5,2031,(-5/2)⟩,(135/1024),⟨562949953421312,2030,0,0,0,(1360258081278809/100000000000000)⟩,0,294928856560,(132049999/5000000),(264100001/10000000),(6871449/1250000)⟩)) (.split (.leaf ⟨⟨9270000000000000000,5,2048,(-5/2)⟩,(135/1024),⟨562949953421312,2040,0,0,0,(680461445183139/50000000000000)⟩,0,303910777436,(132199999/5000000),(264400001/10000000),(4401531/800000)⟩) (.leaf ⟨⟨12500000000000000000,5,2064,(-9/4)⟩,(9009/65536),⟨562949953421312,2064,0,0,0,(170279977161319/12500000000000)⟩,0,310050182389,(132299999/5000000),(264600001/10000000),(564965273/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K36End39D2

namespace ClosedCusp.Dyadic236PriceJ4K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(173/800),(87/400),(587047973241/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨10000000000000000000,5,2015,(-9/4)⟩,(549/4096),⟨562949953421312,2012,0,0,0,(339562775230133/25000000000000)⟩,0,332531357211,(132649999/5000000),(265300001/10000000),(21915011/4000000)⟩) (.leaf ⟨⟨10500000000000000000,5,2031,(-9/4)⟩,(549/4096),⟨562949953421312,2030,0,0,0,(1360258081278809/100000000000000)⟩,0,342658444720,(132799999/5000000),(265600001/10000000),(548346853/100000000)⟩)) (.split (.leaf ⟨⟨8590000000000000000,5,2048,(-5/2)⟩,(263/2048),⟨562949953421312,2040,0,0,0,(680461445183139/50000000000000)⟩,0,353093947959,(132949999/5000000),(265900001/10000000),(535430571/100000000)⟩) (.leaf ⟨⟨9010000000000000000,5,2064,(-5/2)⟩,(263/2048),⟨562949953421312,2064,0,0,0,(170279977161319/12500000000000)⟩,0,363847259586,(133099999/5000000),(266200001/10000000),(535903713/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K40End43D2

namespace ClosedCusp.Dyadic236PriceJ4K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/400),(7/32),(2336172952483/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨9270000000000000000,5,2015,(-9/4)⟩,(267/2048),⟨562949953421312,2012,0,0,0,(339562775230133/25000000000000)⟩,0,390229162633,(133449999/5000000),(266900001/10000000),(532481621/100000000)⟩) (.leaf ⟨⟨9730000000000000000,5,2031,(-9/4)⟩,(535/4096),⟨562949953421312,2030,0,0,0,(1360258081278809/100000000000000)⟩,0,398112314636,(133549999/5000000),(267100001/10000000),(133412533/25000000)⟩)) (.split (.leaf ⟨⟨13100000000000000000,5,2048,(-2)⟩,(557/4096),⟨281474976710656,2040,0,0,0,(8504948682897/625000000000)⟩,0,410236639640,(133699999/5000000),(267400001/10000000),(273730513/50000000)⟩) (.leaf ⟨⟨13700000000000000000,5,2064,(-2)⟩,(557/4096),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,422730205310,(133849999/5000000),(267700001/10000000),(68491097/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K44End47D2

namespace ClosedCusp.Dyadic236PriceJ4K48End51D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(11/50),(2323402555561/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14100000000000000000,5,2015,(-7/4)⟩,(141/1024),⟨281474976710656,2012,0,0,0,(1358122708892449/100000000000000)⟩,0,453381603659,(134199999/5000000),(268400001/10000000),(272242731/50000000)⟩) (.leaf ⟨⟨11500000000000000000,5,2031,(-2)⟩,(271/2048),⟨281474976710656,2030,0,0,0,(1360127657403343/100000000000000)⟩,0,467189129101,(134349999/5000000),(268700001/10000000),(132915391/25000000)⟩)) (.split (.leaf ⟨⟨12100000000000000000,5,2048,(-2)⟩,(271/2048),⟨281474976710656,2040,0,0,0,(8504948682897/625000000000)⟩,0,481417156296,(134499999/5000000),(269000001/10000000),(106425413/20000000)⟩) (.leaf ⟨⟨12700000000000000000,5,2064,(-2)⟩,(271/2048),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,496078491428,(134649999/5000000),(269300001/10000000),(21303703/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K48End51D2

namespace ClosedCusp.Dyadic236PriceJ4K52End55D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(177/800),(2311876924139/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13100000000000000000,5,2015,(-7/4)⟩,(551/4096),⟨281474976710656,2012,0,0,0,(1358122708892449/100000000000000)⟩,0,526754272154,(134949999/5000000),(269900001/10000000),(264962537/50000000)⟩) (.leaf ⟨⟨10700000000000000000,5,2031,(-2)⟩,(33/256),⟨281474976710656,2030,0,0,0,(1360127657403343/100000000000000)⟩,0,542796328020,(135099999/5000000),(270200001/10000000),(517283079/100000000)⟩)) (.split (.leaf ⟨⟨11200000000000000000,5,2048,(-2)⟩,(33/256),⟨281474976710656,2040,0,0,0,(8504948682897/625000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(258873037/50000000)⟩) (.leaf ⟨⟨11800000000000000000,5,2064,(-2)⟩,(33/256),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,576360978423,(135399999/5000000),(270800001/10000000),(129552269/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K52End55D2

namespace ClosedCusp.Dyadic236PriceJ4K56End59D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(143765203543/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15600000000000000000,5,2015,(-3/2)⟩,(559/4096),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,618151864714,(135749999/5000000),(271500001/10000000),(263989459/50000000)⟩) (.leaf ⟨⟨16300000000000000000,5,2031,(-3/2)⟩,(559/4096),⟨281474976710656,2030,0,0,0,(1360127657403343/100000000000000)⟩,0,636977391666,(135899999/5000000),(271800001/10000000),(528436809/100000000)⟩)) (.split (.leaf ⟨⟨13300000000000000000,5,2048,(-7/4)⟩,(537/4096),⟨281474976710656,2040,0,0,0,(8504948682897/625000000000)⟩,0,649845188545,(135999999/5000000),(272000001/10000000),(103305207/20000000)⟩) (.leaf ⟨⟨14000000000000000000,5,2064,(-7/4)⟩,(537/4096),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,669635920904,(136149999/5000000),(272300001/10000000),(258492593/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K56End59D2

namespace ClosedCusp.Dyadic236PriceJ4K60End61D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(1142716936387/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15100000000000000000,5,2015,(-3/2)⟩,(4353/32768),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,718190003631,(136499999/5000000),(273000001/10000000),(64216487/12500000)⟩) (.leaf ⟨⟨15900000000000000000,5,2031,(-3/2)⟩,(17/128),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,740062145482,(136649999/5000000),(273300001/10000000),(257093637/50000000)⟩)) (.split (.leaf ⟨⟨16600000000000000000,5,2048,(-3/2)⟩,(17/128),⟨281474976710656,2040,0,0,0,(8504948682897/625000000000)⟩,0,762600393219,(136799999/5000000),(273600001/10000000),(257321329/50000000)⟩) (.leaf ⟨⟨17500000000000000000,5,2064,(-3/2)⟩,(17/128),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,785825032787,(136949999/5000000),(273900001/10000000),(8048407/1562500)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ4K60End61D2
