import S8.RealRows.ActualS8Row240
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle240

namespace ClosedCusp.Dyadic240PriceJ5K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(113/480),(1097115196677/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨40800000000000000000,5,2292,(-1/2)⟩,(515/4096),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,4898744187831,(146099999/5000000),(292200001/10000000),(112315887/25000000)⟩) (.leaf ⟨⟨38400000000000000000,5,2368,(-3/4)⟩,(493/4096),⟨140737488355328,2358,0,0,0,(1385984000062311/100000000000000)⟩,0,5523318648472,(146699999/5000000),(293400001/10000000),(54895759/12500000)⟩)) (.split (.leaf ⟨⟨46400000000000000000,5,2445,(-3/4)⟩,(493/4096),⟨140737488355328,2442,0,0,0,(1392866699129399/100000000000000)⟩,0,6227524386422,(147299999/5000000),(294600001/10000000),(110216201/25000000)⟩) (.leaf ⟨⟨56000000000000000000,5,2525,(-3/4)⟩,(123/1024),⟨140737488355328,2522,0,0,0,(1396772073671849/100000000000000)⟩,0,7021514138825,(147899999/5000000),(295800001/10000000),(221281741/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K36End39D2

namespace ClosedCusp.Dyadic240PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(217479705499/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨35800000000000000000,5,2292,(-1/2)⟩,(123/1024),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,6612612988005,(147599999/5000000),(295200001/10000000),(424297471/100000000)⟩) (.leaf ⟨⟨43300000000000000000,5,2368,(-1/2)⟩,(491/4096),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,7455700324689,(148199999/5000000),(296400001/10000000),(425968609/100000000)⟩)) (.split (.leaf ⟨⟨52200000000000000000,5,2445,(-1/2)⟩,(245/2048),⟨140737488355328,2442,0,0,0,(1392866699129399/100000000000000)⟩,0,8490763147318,(148849999/5000000),(297700001/10000000),(106763817/25000000)⟩) (.leaf ⟨⟨63100000000000000000,5,2525,(-1/2)⟩,(245/2048),⟨140737488355328,2522,0,0,0,(1396772073671849/100000000000000)⟩,0,9573308716108,(149449999/5000000),(298900001/10000000),(85745267/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K0End3D2

namespace ClosedCusp.Dyadic240PriceJ6K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(6/25),(43194346243/20000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨30600000000000000000,5,2292,(-1/2)⟩,(235/2048),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,8662287940744,(148949999/5000000),(297900001/10000000),(201302619/50000000)⟩) (.leaf ⟨⟨37000000000000000000,5,2368,(-1/2)⟩,(469/4096),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,9864859371450,(149599999/5000000),(299200001/10000000),(403686267/100000000)⟩)) (.split (.leaf ⟨⟨44600000000000000000,5,2445,(-1/2)⟩,(469/4096),⟨140737488355328,2442,0,0,0,(1392866699129399/100000000000000)⟩,0,11122597882583,(150199999/5000000),(300400001/10000000),(405332709/100000000)⟩) (.leaf ⟨⟨53800000000000000000,5,2525,(-1/2)⟩,(117/1024),⟨140737488355328,2522,0,0,0,(1396772073671849/100000000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(406979083/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K8End11D2

namespace ClosedCusp.Dyadic240PriceJ6K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(193/800),(5377472589/2500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨28300000000000000000,5,2292,(-1/2)⟩,(459/4096),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,10165289066125,(299499999/10000000),(299500001/10000000),(78030773/20000000)⟩) (.leaf ⟨⟨34200000000000000000,5,2368,(-1/2)⟩,(229/2048),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,11461331417450,(150349999/5000000),(300700001/10000000),(391785511/100000000)⟩)) (.split (.leaf ⟨⟨41200000000000000000,5,2445,(-1/2)⟩,(229/2048),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,13052489528882,(150999999/5000000),(302000001/10000000),(19643129/5000000)⟩) (.leaf ⟨⟨49700000000000000000,5,2525,(-1/2)⟩,(457/4096),⟨140737488355328,2522,0,0,0,(1396772073671849/100000000000000)⟩,0,14716640849087,(151599999/5000000),(303200001/10000000),(98623513/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K12End15D2

namespace ClosedCusp.Dyadic240PriceJ6K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(97/400),(535680525341/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨26200000000000000000,5,2292,(-1/2)⟩,(7/64),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,11810380924255,(150499999/5000000),(301000001/10000000),(378477753/100000000)⟩) (.leaf ⟨⟨31600000000000000000,5,2368,(-1/2)⟩,(447/4096),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,13449997014417,(151149999/5000000),(302300001/10000000),(379550039/100000000)⟩)) (.split (.leaf ⟨⟨38100000000000000000,5,2445,(-1/2)⟩,(447/4096),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,15164829287508,(151749999/5000000),(303500001/10000000),(190583143/50000000)⟩) (.leaf ⟨⟨46000000000000000000,5,2525,(-1/2)⟩,(223/2048),⟨140737488355328,2522,0,0,0,(1396772073671849/100000000000000)⟩,0,17270138020886,(152399999/5000000),(304800001/10000000),(382238761/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K16End19D2

namespace ClosedCusp.Dyadic240PriceJ6K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(39/160),(2133999401613/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨24200000000000000000,5,2292,(-1/2)⟩,(435/4096),⟨70368744177664,2288,0,0,0,(1379848314839237/100000000000000)⟩,0,13859610405168,(151299999/5000000),(302600001/10000000),(366475847/100000000)⟩) (.leaf ⟨⟨29200000000000000000,5,2368,(-1/2)⟩,(435/4096),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,15783717711226,(151949999/5000000),(303900001/10000000),(73508633/20000000)⟩)) (.split (.leaf ⟨⟨35200000000000000000,5,2445,(-1/2)⟩,(217/2048),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,17796092025625,(152549999/5000000),(305100001/10000000),(184571821/50000000)⟩) (.leaf ⟨⟨42500000000000000000,5,2525,(-1/2)⟩,(217/2048),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,20266694711039,(153199999/5000000),(306400001/10000000),(370211069/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K20End23D2

namespace ClosedCusp.Dyadic240PriceJ6K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(49/200),(197/800),(105903712697/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20700000000000000000,5,2292,(-1/2)⟩,(413/4096),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,18896540898493,(152849999/5000000),(305700001/10000000),(5369741/1562500)⟩) (.leaf ⟨⟨25000000000000000000,5,2368,(-1/2)⟩,(103/1024),⟨70368744177664,2358,0,0,0,(1385728949605369/100000000000000)⟩,0,21519917121859,(153499999/5000000),(307000001/10000000),(344718833/100000000)⟩)) (.split (.leaf ⟨⟨30100000000000000000,5,2445,(-1/2)⟩,(411/4096),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,24507492425166,(154149999/5000000),(308300001/10000000),(345774399/100000000)⟩) (.leaf ⟨⟨36300000000000000000,5,2525,(-1/2)⟩,(411/4096),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,27632120549481,(309499999/10000000),(309500001/10000000),(173671021/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K28End31D2

namespace ClosedCusp.Dyadic240PriceJ6K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79399559166666666666666803467/320830293333333333333333888000),(2110154142269/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨24700000000000000000,5,2292,(-1/4)⟩,(423/4096),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(171289979/50000000)⟩) (.leaf ⟨⟨29700000000000000000,5,2368,(-1/4)⟩,(211/2048),⟨35184372088832,2358,0,0,0,(1385412631728737/100000000000000)⟩,0,25253856685344,(154299999/5000000),(308600001/10000000),(343623429/100000000)⟩)) (.split (.leaf ⟨⟨35800000000000000000,5,2445,(-1/4)⟩,(211/2048),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,28473643902962,(154899999/5000000),(309800001/10000000),(345177021/100000000)⟩) (.leaf ⟨⟨43100000000000000000,5,2525,(-1/4)⟩,(421/4096),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,32426593853372,(155549999/5000000),(311100001/10000000),(346220477/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ6K32End35D2

namespace ClosedCusp.Dyadic240PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(525418470289/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨23400000000000000000,5,2292,(-1/4)⟩,(413/4096),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,25764018431232,(154399999/5000000),(308800001/10000000),(331837769/100000000)⟩) (.leaf ⟨⟨28200000000000000000,5,2368,(-1/4)⟩,(413/4096),⟨35184372088832,2358,0,0,0,(1385412631728737/100000000000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(166437301/50000000)⟩)) (.split (.leaf ⟨⟨33900000000000000000,5,2445,(-1/4)⟩,(103/1024),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,33414130656876,(155699999/5000000),(311400001/10000000),(66782313/20000000)⟩) (.leaf ⟨⟨40800000000000000000,5,2525,(-1/4)⟩,(411/4096),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,38052960396168,(156349999/5000000),(312700001/10000000),(334948639/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K0End3D2

namespace ClosedCusp.Dyadic240PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(599/2400),(1048804637503/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨21600000000000000000,5,2292,(-1/4)⟩,(405/4096),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,28759808781682,(154949999/5000000),(309900001/10000000),(162107517/50000000)⟩) (.leaf ⟨⟨26000000000000000000,5,2368,(-1/4)⟩,(101/1024),⟨35184372088832,2358,0,0,0,(1385412631728737/100000000000000)⟩,0,32752486539569,(311199999/10000000),(311200001/10000000),(325247201/100000000)⟩)) (.split (.leaf ⟨⟨31300000000000000000,5,2445,(-1/4)⟩,(403/4096),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,37299461295718,(156249999/5000000),(312500001/10000000),(326279469/100000000)⟩) (.leaf ⟨⟨37700000000000000000,5,2525,(-1/4)⟩,(403/4096),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,42055025176529,(156849999/5000000),(313700001/10000000),(163902329/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K4End7D2

namespace ClosedCusp.Dyadic240PriceJ7K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(599/2400),(301/1200),(523347181383/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12100000000000000000,5,2292,(-3/4)⟩,(351/4096),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,33414130656876,(155699999/5000000),(311400001/10000000),(147143701/50000000)⟩) (.leaf ⟨⟨14600000000000000000,5,2368,(-3/4)⟩,(351/4096),⟨35184372088832,2358,0,0,0,(1385412631728737/100000000000000)⟩,0,38052960396168,(156349999/5000000),(312700001/10000000),(295319517/100000000)⟩)) (.split (.leaf ⟨⟨17500000000000000000,5,2445,(-3/4)⟩,(175/2048),⟨70368744177664,2442,0,0,0,(1392597255227281/100000000000000)⟩,0,43335791368684,(156999999/5000000),(314000001/10000000),(74087907/25000000)⟩) (.leaf ⟨⟨21100000000000000000,5,2525,(-3/4)⟩,(349/4096),⟨70368744177664,2522,0,0,0,(1396494268600643/100000000000000)⟩,0,49352029224492,(315299999/10000000),(315300001/10000000),(297383731/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K8End11D2

namespace ClosedCusp.Dyadic240PriceJ7K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(301/1200),(121/480),(521980202589/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨18500000000000000000,5,2292,(-1/4)⟩,(195/2048),⟨35184372088832,2288,0,0,0,(1379546418093969/100000000000000)⟩,0,39211845570585,(156499999/5000000),(313000001/10000000),(310252139/100000000)⟩) (.leaf ⟨⟨26800000000000000000,5,2445,(-1/4)⟩,(97/1024),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,50855022274184,(157799999/5000000),(315600001/10000000),(62456019/20000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K12End15D2

namespace ClosedCusp.Dyadic240PriceJ7K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/75),(611/2400),(1037120223121/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨15800000000000000000,5,2292,(-1/4)⟩,(185/2048),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,53462415022408,(158049999/5000000),(316100001/10000000),(289627483/100000000)⟩) (.leaf ⟨⟨22900000000000000000,5,2445,(-1/4)⟩,(369/4096),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,69337014548374,(318699999/10000000),(318700001/10000000),(291622861/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K20End23D2

namespace ClosedCusp.Dyadic240PriceJ7K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(611/2400),(307/1200),(1033672702543/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨14600000000000000000,5,2292,(-1/4)⟩,(359/4096),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,62738725218272,(158849999/5000000),(317700001/10000000),(279394051/100000000)⟩) (.leaf ⟨⟨21100000000000000000,5,2445,(-1/4)⟩,(179/2048),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,81367740334634,(160149999/5000000),(320300001/10000000),(56274411/20000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K24End27D2

namespace ClosedCusp.Dyadic240PriceJ7K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(307/1200),(617/2400),(1030243709191/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨13500000000000000000,5,2292,(-1/4)⟩,(347/4096),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,72891999303709,(159599999/5000000),(319200001/10000000),(269811229/100000000)⟩) (.leaf ⟨⟨19500000000000000000,5,2445,(-1/4)⟩,(173/2048),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,95485927830731,(160949999/5000000),(321900001/10000000),(271330449/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K28End31D2

namespace ClosedCusp.Dyadic240PriceJ7K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(617/2400),(31/120),(1027120343823/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨12500000000000000000,5,2292,(-1/4)⟩,(169/2048),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,85539553591230,(160399999/5000000),(320800001/10000000),(12999323/5000000)⟩) (.leaf ⟨⟨18000000000000000000,5,2445,(-1/4)⟩,(21/256),⟨35184372088832,2442,0,0,0,(87016477172601/6250000000000)⟩,0,112053774336103,(161749999/5000000),(323500001/10000000),(10459851/4000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ7K32End35D2

namespace ClosedCusp.Dyadic240PriceJ8K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(248682894166666666666667094901/962490880000000000000001664000),(623/2400),(255981250229/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨11600000000000000000,5,2292,(-1/4)⟩,(41/512),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,100381596039095,(161199999/5000000),(322400001/10000000),(250277521/100000000)⟩) (.leaf ⟨⟨16700000000000000000,5,2445,(-1/4)⟩,(327/4096),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,131496322319080,(162549999/5000000),(325100001/10000000),(1967003/781250)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K0End3D2

namespace ClosedCusp.Dyadic240PriceJ8K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(623/2400),(313/1200),(204229593229/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨10700000000000000000,5,2292,(-1/4)⟩,(319/4096),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,116626775617939,(323899999/10000000),(323900001/10000000),(24136727/10000000)⟩) (.leaf ⟨⟨15400000000000000000,5,2445,(-1/4)⟩,(159/2048),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,152776930063142,(163299999/5000000),(326600001/10000000),(48571019/20000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K4End7D2

namespace ClosedCusp.Dyadic240PriceJ8K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(313/1200),(629/2400),(2036524252343/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨9930000000000000000,5,2292,(-1/4)⟩,(155/2048),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,136862789036373,(162749999/5000000),(325500001/10000000),(232147731/100000000)⟩) (.leaf ⟨⟨14200000000000000000,5,2445,(-1/4)⟩,(309/4096),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,179285388265854,(328199999/10000000),(328200001/10000000),(233623567/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K8End11D2

namespace ClosedCusp.Dyadic240PriceJ8K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(629/2400),(79/300),(1015313688117/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨9180000000000000000,5,2292,(-1/4)⟩,(299/4096),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,159011874857757,(326999999/10000000),(327000001/10000000),(111761911/50000000)⟩) (.leaf ⟨⟨13200000000000000000,5,2445,(-1/4)⟩,(297/4096),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,210393352139966,(164899999/5000000),(329800001/10000000),(8983711/4000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K12End15D2

namespace ClosedCusp.Dyadic240PriceJ8K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79/300),(127/480),(2025143050399/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨8490000000000000000,5,2292,(-1/4)⟩,(289/4096),⟨17592186044416,2288,0,0,0,(1379172113715403/100000000000000)⟩,0,186602163762366,(164299999/5000000),(328600001/10000000),(107348277/50000000)⟩) (.leaf ⟨⟨12200000000000000000,5,2445,(-1/4)⟩,(9/128),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(216145631/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K16End19D2

namespace ClosedCusp.Dyadic240PriceJ8K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(319/1200),(641/2400),(1007329962067/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨7270000000000000000,5,2292,(-1/4)⟩,(17/256),⟨8796093022208,2288,0,0,0,(689354483257349/50000000000000)⟩,0,254418076425016,(331699999/10000000),(331700001/10000000),(49500669/25000000)⟩) (.leaf ⟨⟨10400000000000000000,5,2445,(-1/4)⟩,(135/2048),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,336628141715484,(334499999/10000000),(334500001/10000000),(199055107/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K24End27D2

namespace ClosedCusp.Dyadic240PriceJ8K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(641/2400),(161/600),(2009826441473/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨6720000000000000000,5,2292,(-1/4)⟩,(263/4096),⟨8796093022208,2288,0,0,0,(689354483257349/50000000000000)⟩,0,298562378461581,(333299999/10000000),(333300001/10000000),(9487839/5000000)⟩) (.leaf ⟨⟨9640000000000000000,5,2445,(-1/4)⟩,(131/2048),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,391106102111038,(335999999/10000000),(336000001/10000000),(4779009/2500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K28End31D2

namespace ClosedCusp.Dyadic240PriceJ8K32End34D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(161/600),(259167110833333333333333779401/962490880000000000000001664000),(400793613697/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨6340000000000000000,5,2292,(-1/4)⟩,(127/2048),⟨8796093022208,2288,0,0,0,(689354483257349/50000000000000)⟩,0,346879994887065,(167399999/5000000),(334800001/10000000),(182054403/100000000)⟩) (.leaf ⟨⟨9090000000000000000,5,2445,(-1/4)⟩,(253/4096),⟨17592186044416,2442,0,0,0,(278370261506279/20000000000000)⟩,0,458967262538535,(337599999/10000000),(337600001/10000000),(91545823/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ8K32End34D2
