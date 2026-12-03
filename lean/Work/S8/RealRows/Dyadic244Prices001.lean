import S8.RealRows.ActualS8Row244
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle244

namespace ClosedCusp.Dyadic244PriceJ5K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(281/1200),(275220089713/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨73200000000000000000,5,2608,(-3/4)⟩,(501/4096),⟨281474976710656,2594,0,0,0,(700940679160021/50000000000000)⟩,0,6813997034770,(147749999/5000000),(295500001/10000000),(45481589/10000000)⟩) (.leaf ⟨⟨108000000000000000000,6,2672,(-1/2)⟩,(521/4096),⟨281474976710656,2672,0,0,0,(87914306184809/6250000000000)⟩,0,7455700324689,(148199999/5000000),(296400001/10000000),(29252059/6250000)⟩)) (.split (.leaf ⟨⟨97300000000000000000,6,2737,(-3/4)⟩,(501/4096),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,8157835562287,(148649999/5000000),(297300001/10000000),(228692123/50000000)⟩) (.leaf ⟨⟨112000000000000000000,6,2804,(-3/4)⟩,(125/1024),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,8926093882951,(149099999/5000000),(298200001/10000000),(114667097/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K32End35D2

namespace ClosedCusp.Dyadic244PriceJ5K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(113/480),(1096107046423/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨86900000000000000000,6,2608,(-1/2)⟩,(255/2048),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,7996299595209,(148549999/5000000),(297100001/10000000),(453207777/100000000)⟩) (.leaf ⟨⟨78000000000000000000,5,2672,(-3/4)⟩,(489/4096),⟨281474976710656,2672,0,0,0,(87914306184809/6250000000000)⟩,0,8749345381880,(148999999/5000000),(298000001/10000000),(88545207/20000000)⟩)) (.split (.leaf ⟨⟨115000000000000000000,6,2737,(-1/2)⟩,(509/4096),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,9573308716108,(149449999/5000000),(298900001/10000000),(113938459/25000000)⟩) (.leaf ⟨⟨132000000000000000000,6,2804,(-1/2)⟩,(509/4096),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,10474868207136,(149899999/5000000),(299800001/10000000),(45702683/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K36End39D2

namespace ClosedCusp.Dyadic244PriceJ5K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(113/480),(227714460833333333333333725901/962490880000000000000001664000),(1091359510669/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨80700000000000000000,6,2608,(-1/2)⟩,(499/4096),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,9290374684828,(149299999/5000000),(298600001/10000000),(110124321/25000000)⟩) (.leaf ⟨⟨92900000000000000000,6,2672,(-1/2)⟩,(249/2048),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,10267451919698,(149799999/5000000),(299600001/10000000),(220583809/50000000)⟩)) (.split (.leaf ⟨⟨107000000000000000000,6,2737,(-1/2)⟩,(249/2048),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,11234381849713,(150249999/5000000),(300500001/10000000),(55303831/12500000)⟩) (.leaf ⟨⟨123000000000000000000,6,2804,(-1/2)⟩,(249/2048),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,12292371713281,(150699999/5000000),(301400001/10000000),(443693649/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K40End43D2

namespace ClosedCusp.Dyadic244PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(67911175637/31250000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨76100000000000000000,5,2608,(-1/2)⟩,(61/512),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,10793875436609,(150049999/5000000),(300100001/10000000),(428229811/100000000)⟩) (.leaf ⟨⟨87700000000000000000,6,2672,(-1/2)⟩,(487/4096),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,11929077225871,(150549999/5000000),(301100001/10000000),(214450489/50000000)⟩)) (.split (.leaf ⟨⟨101000000000000000000,6,2737,(-1/2)⟩,(243/2048),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,13052489528882,(150999999/5000000),(302000001/10000000),(43015431/10000000)⟩) (.leaf ⟨⟨116000000000000000000,6,2804,(-1/2)⟩,(243/2048),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,14281698380834,(151449999/5000000),(302900001/10000000),(431407607/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K0End3D2

namespace ClosedCusp.Dyadic244PriceJ6K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(191/800),(2166819913883/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨70300000000000000000,5,2608,(-1/2)⟩,(477/4096),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,12170060571117,(150649999/5000000),(301300001/10000000),(418640689/100000000)⟩) (.leaf ⟨⟨81000000000000000000,6,2672,(-1/2)⟩,(119/1024),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,13316167308051,(151099999/5000000),(302200001/10000000),(26242893/6250000)⟩)) (.split (.leaf ⟨⟨93200000000000000000,6,2737,(-1/2)⟩,(119/1024),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,14570207825985,(151549999/5000000),(303100001/10000000),(421131851/100000000)⟩) (.leaf ⟨⟨107000000000000000000,6,2804,(-1/2)⟩,(475/4096),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,16102569959597,(152049999/5000000),(304100001/10000000),(421803507/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K4End7D2

namespace ClosedCusp.Dyadic244PriceJ6K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(6/25),(539506115597/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨65000000000000000000,5,2608,(-1/2)⟩,(233/2048),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,14281698380834,(151449999/5000000),(302900001/10000000),(101489259/25000000)⟩) (.leaf ⟨⟨74800000000000000000,5,2672,(-1/2)⟩,(465/4096),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,15626667095943,(151899999/5000000),(303800001/10000000),(407191707/100000000)⟩)) (.split (.leaf ⟨⟨86100000000000000000,6,2737,(-1/2)⟩,(465/4096),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,17098297276404,(152349999/5000000),(304700001/10000000),(408426341/100000000)⟩) (.leaf ⟨⟨99100000000000000000,6,2804,(-1/2)⟩,(29/256),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,18896540898493,(152849999/5000000),(305700001/10000000),(40909801/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K8End11D2

namespace ClosedCusp.Dyadic244PriceJ6K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(193/800),(429880355133/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨60000000000000000000,5,2608,(-1/2)⟩,(227/2048),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,16759728306135,(152249999/5000000),(304500001/10000000),(39350447/10000000)⟩) (.leaf ⟨⟨69100000000000000000,5,2672,(-1/2)⟩,(227/2048),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,18338063714460,(305399999/10000000),(305400001/10000000),(78945573/20000000)⟩)) (.split (.leaf ⟨⟨79500000000000000000,5,2737,(-1/2)⟩,(227/2048),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,20065037729309,(153149999/5000000),(306300001/10000000),(395951237/100000000)⟩) (.leaf ⟨⟨91500000000000000000,6,2804,(-1/2)⟩,(453/4096),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(396622461/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K12End15D2

namespace ClosedCusp.Dyadic244PriceJ6K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(97/400),(133829596871/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨55400000000000000000,5,2608,(-1/2)⟩,(111/1024),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,19472026244891,(305999999/10000000),(306000001/10000000),(190911279/50000000)⟩) (.leaf ⟨⟨63800000000000000000,5,2672,(-1/2)⟩,(443/4096),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,21519917121859,(153499999/5000000),(307000001/10000000),(382492627/100000000)⟩)) (.split (.leaf ⟨⟨73400000000000000000,5,2737,(-1/2)⟩,(443/4096),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,23546539902205,(153949999/5000000),(307900001/10000000),(95926099/25000000)⟩) (.leaf ⟨⟨84400000000000000000,6,2804,(-1/2)⟩,(221/2048),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,26022951121225,(154449999/5000000),(308900001/10000000),(384374731/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K16End19D2

namespace ClosedCusp.Dyadic244PriceJ6K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(39/160),(2132823652317/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨51200000000000000000,5,2608,(-1/2)⟩,(27/256),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,22850634478617,(153799999/5000000),(307600001/10000000),(369815061/100000000)⟩) (.leaf ⟨⟨58900000000000000000,5,2672,(-1/2)⟩,(431/4096),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,25253856685344,(154299999/5000000),(308600001/10000000),(185241933/50000000)⟩)) (.split (.leaf ⟨⟨67700000000000000000,5,2737,(-1/2)⟩,(431/4096),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,27632120549481,(309499999/10000000),(309500001/10000000),(185841857/50000000)⟩) (.leaf ⟨⟨77900000000000000000,5,2804,(-1/2)⟩,(215/2048),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,30538216036046,(155249999/5000000),(310500001/10000000),(93088183/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K20End23D2

namespace ClosedCusp.Dyadic244PriceJ6K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(39/160),(49/200),(2124409345091/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨47300000000000000000,5,2608,(-1/2)⟩,(419/4096),⟨140737488355328,2594,0,0,0,(175206042393759/12500000000000)⟩,0,26815467969717,(154599999/5000000),(309200001/10000000),(89508099/25000000)⟩) (.leaf ⟨⟨54400000000000000000,5,2672,(-1/2)⟩,(419/4096),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,29635675354721,(155099999/5000000),(310200001/10000000),(89674879/25000000)⟩)) (.split (.leaf ⟨⟨62500000000000000000,5,2737,(-1/2)⟩,(419/4096),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,32426593853372,(155549999/5000000),(311100001/10000000),(44985893/12500000)⟩) (.leaf ⟨⟨71900000000000000000,5,2804,(-1/2)⟩,(209/2048),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,35836928498997,(156049999/5000000),(312100001/10000000),(72110883/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K24End27D2

namespace ClosedCusp.Dyadic244PriceJ6K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(49/200),(197/800),(1058252043531/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨56100000000000000000,5,2608,(-1/4)⟩,(429/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,31468243173196,(155399999/5000000),(310800001/10000000),(356859967/100000000)⟩) (.leaf ⟨⟨50200000000000000000,5,2672,(-1/2)⟩,(51/512),⟨140737488355328,2672,0,0,0,(281277419191379/20000000000000)⟩,0,34777787197949,(155899999/5000000),(311800001/10000000),(43392193/12500000)⟩)) (.split (.leaf ⟨⟨74200000000000000000,5,2737,(-1/4)⟩,(107/1024),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,38052960396168,(156349999/5000000),(312700001/10000000),(35869559/10000000)⟩) (.leaf ⟨⟨66400000000000000000,5,2804,(-1/2)⟩,(407/4096),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,42055025176529,(156849999/5000000),(313700001/10000000),(43622221/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K28End31D2

namespace ClosedCusp.Dyadic244PriceJ6K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79399559166666666666666803467/320830293333333333333333888000),(2108815103727/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨51900000000000000000,5,2608,(-1/4)⟩,(419/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,36928325454759,(156199999/5000000),(312400001/10000000),(17267473/5000000)⟩) (.leaf ⟨⟨59600000000000000000,5,2672,(-1/4)⟩,(209/2048),⟨70368744177664,2672,0,0,0,(1406088104016299/100000000000000)⟩,0,40812111345833,(156699999/5000000),(313400001/10000000),(3460061/1000000)⟩)) (.split (.leaf ⟨⟨68600000000000000000,5,2737,(-1/4)⟩,(209/2048),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,44655562698324,(157149999/5000000),(314300001/10000000),(173585269/50000000)⟩) (.leaf ⟨⟨78800000000000000000,5,2804,(-1/4)⟩,(417/4096),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,49352029224492,(315299999/10000000),(315300001/10000000),(347827277/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ6K32End35D2

namespace ClosedCusp.Dyadic244PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(2100259401383/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨49100000000000000000,5,2608,(-1/4)⟩,(409/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,43335791368684,(156999999/5000000),(314000001/10000000),(334106067/100000000)⟩) (.leaf ⟨⟨56500000000000000000,5,2672,(-1/4)⟩,(51/512),⟨70368744177664,2672,0,0,0,(1406088104016299/100000000000000)⟩,0,47416908479628,(157449999/5000000),(314900001/10000000),(335258063/100000000)⟩)) (.split (.leaf ⟨⟨64900000000000000000,5,2737,(-1/4)⟩,(51/512),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,52403788276740,(157949999/5000000),(315900001/10000000),(67182439/20000000)⟩) (.leaf ⟨⟨74600000000000000000,5,2804,(-1/4)⟩,(407/4096),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,57915142800446,(158449999/5000000),(316900001/10000000),(84141631/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K0End3D2

namespace ClosedCusp.Dyadic244PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(599/2400),(2096403666549/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨45400000000000000000,5,2608,(-1/4)⟩,(401/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,47893456332463,(157499999/5000000),(315000001/10000000),(326979473/100000000)⟩) (.leaf ⟨⟨52200000000000000000,5,2672,(-1/4)⟩,(25/256),⟨70368744177664,2672,0,0,0,(1406088104016299/100000000000000)⟩,0,52930455104764,(157999999/5000000),(316000001/10000000),(327631537/100000000)⟩)) (.split (.leaf ⟨⟨59900000000000000000,5,2737,(-1/4)⟩,(25/256),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,58497199662294,(158499999/5000000),(317000001/10000000),(2564717/781250)⟩) (.leaf ⟨⟨68900000000000000000,5,2804,(-1/4)⟩,(25/256),⟨70368744177664,2804,0,0,0,(1417305815009303/100000000000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(329426789/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K4End7D2

namespace ClosedCusp.Dyadic244PriceJ7K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(599/2400),(301/1200),(2092091634253/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨25400000000000000000,5,2608,(-3/4)⟩,(347/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,56203491655517,(158299999/5000000),(316600001/10000000),(296642853/100000000)⟩) (.leaf ⟨⟨29200000000000000000,5,2672,(-3/4)⟩,(347/4096),⟨70368744177664,2672,0,0,0,(1406088104016299/100000000000000)⟩,0,62114464471985,(158799999/5000000),(317600001/10000000),(297301051/100000000)⟩)) (.split (.leaf ⟨⟨33500000000000000000,5,2737,(-3/4)⟩,(173/2048),⟨140737488355328,2732,0,0,0,(1412584428779943/100000000000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(37244917/12500000)⟩) (.leaf ⟨⟨38500000000000000000,5,2804,(-3/4)⟩,(173/2048),⟨140737488355328,2804,0,0,0,(708815336402083/50000000000000)⟩,0,75111891171444,(319499999/10000000),(319500001/10000000),(59816519/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K8End11D2

namespace ClosedCusp.Dyadic244PriceJ7K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(301/1200),(121/480),(1044463697069/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨23500000000000000000,5,2608,(-3/4)⟩,(171/2048),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,65955408445447,(159099999/5000000),(318200001/10000000),(145744479/50000000)⟩) (.leaf ⟨⟨31000000000000000000,5,2737,(-3/4)⟩,(341/4096),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,80558117790850,(160099999/5000000),(320200001/10000000),(292792533/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K12End15D2

namespace ClosedCusp.Dyadic244PriceJ7K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(121/480),(19/75),(520587544953/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨21700000000000000000,5,2608,(-3/4)⟩,(83/1024),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,77399388811437,(159899999/5000000),(319800001/10000000),(14060713/5000000)⟩) (.leaf ⟨⟨28600000000000000000,5,2737,(-3/4)⟩,(331/4096),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,94535826974201,(160899999/5000000),(321800001/10000000),(141254511/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K16End19D2

namespace ClosedCusp.Dyadic244PriceJ7K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/75),(611/2400),(1036469867513/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨25700000000000000000,5,2608,(-1/2)⟩,(343/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,90829024178344,(321399999/10000000),(321400001/10000000),(140175641/50000000)⟩) (.leaf ⟨⟨33900000000000000000,5,2737,(-1/2)⟩,(171/2048),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,110938820652426,(161699999/5000000),(323400001/10000000),(35203703/12500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K20End23D2

namespace ClosedCusp.Dyadic244PriceJ7K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(611/2400),(307/1200),(2066506781483/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨23800000000000000000,5,2608,(-1/2)⟩,(333/4096),⟨70368744177664,2594,0,0,0,(87584993517563/6250000000000)⟩,0,106588847274864,(161499999/5000000),(323000001/10000000),(33790961/12500000)⟩) (.leaf ⟨⟨31300000000000000000,5,2737,(-1/2)⟩,(83/1024),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(135798313/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K24End27D2

namespace ClosedCusp.Dyadic244PriceJ7K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(307/1200),(617/2400),(515009376901/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨21900000000000000000,5,2608,(-1/2)⟩,(321/4096),⟨35184372088832,2594,0,0,0,(5472669844859/390625000000)⟩,0,125083171003539,(162299999/5000000),(324600001/10000000),(52102269/20000000)⟩) (.leaf ⟨⟨28900000000000000000,5,2737,(-1/2)⟩,(5/64),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,151256774209723,(326499999/10000000),(326500001/10000000),(131099491/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K28End31D2

namespace ClosedCusp.Dyadic244PriceJ7K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(617/2400),(31/120),(2054147151947/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨20300000000000000000,5,2608,(-1/2)⟩,(39/512),⟨35184372088832,2594,0,0,0,(5472669844859/390625000000)⟩,0,145325911260949,(163049999/5000000),(326100001/10000000),(25132013/10000000)⟩) (.leaf ⟨⟨26700000000000000000,5,2737,(-1/2)⟩,(311/4096),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,177501468846264,(328099999/10000000),(328100001/10000000),(126284019/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ7K32End35D2

namespace ClosedCusp.Dyadic244PriceJ8K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(248682894166666666666667094901/962490880000000000000001664000),(623/2400),(2047827741629/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨18700000000000000000,5,2608,(-1/2)⟩,(151/2048),⟨35184372088832,2594,0,0,0,(5472669844859/390625000000)⟩,0,172255507640156,(163899999/5000000),(327800001/10000000),(241403581/100000000)⟩) (.leaf ⟨⟨24600000000000000000,5,2737,(-1/2)⟩,(301/4096),⟨70368744177664,2732,0,0,0,(70613566286547/5000000000000)⟩,0,210393352139966,(164899999/5000000),(329800001/10000000),(242639961/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ8K0End3D2

namespace ClosedCusp.Dyadic244PriceJ8K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(623/2400),(313/1200),(2042544399699/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨17300000000000000000,5,2608,(-1/2)⟩,(293/4096),⟨35184372088832,2594,0,0,0,(5472669844859/390625000000)⟩,0,200132347274877,(329299999/10000000),(329300001/10000000),(232689597/100000000)⟩) (.leaf ⟨⟨22700000000000000000,5,2737,(-1/2)⟩,(73/1024),⟨35184372088832,2732,0,0,0,(705942695678921/50000000000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(116957191/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ8K4End7D2

namespace ClosedCusp.Dyadic244PriceJ8K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(313/1200),(629/2400),(2037049090813/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨16000000000000000000,5,2608,(-1/2)⟩,(283/4096),⟨35184372088832,2594,0,0,0,(5472669844859/390625000000)⟩,0,234857485164177,(330899999/10000000),(165450001/5000000),(223676041/100000000)⟩) (.leaf ⟨⟨21000000000000000000,5,2737,(-1/2)⟩,(283/4096),⟨35184372088832,2732,0,0,0,(705942695678921/50000000000000)⟩,0,286855580154086,(332899999/10000000),(332900001/10000000),(22488837/10000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ8K8End11D2
