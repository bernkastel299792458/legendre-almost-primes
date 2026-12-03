import S8.RealRows.ActualS8Row247
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle247

namespace ClosedCusp.Dyadic247PriceJ5K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(281/1200),(17614114517/8000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨165000000000000000000,6,2873,(-1/2)⟩,(65/512),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,9766702380663,(149549999/5000000),(299100001/10000000),(471880777/100000000)⟩) (.leaf ⟨⟨148000000000000000000,6,2943,(-3/4)⟩,(125/1024),⟨562949953421312,2940,0,0,0,(712734723637577/50000000000000)⟩,0,10686474581524,(149999999/5000000),(300000001/10000000),(115309151/25000000)⟩)) (.split (.leaf ⟨⟨171000000000000000000,6,3015,(-3/4)⟩,(499/4096),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,11692865670573,(150449999/5000000),(300900001/10000000),(231260339/50000000)⟩) (.leaf ⟨⟨197000000000000000000,6,3089,(-3/4)⟩,(499/4096),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,12794032919560,(150899999/5000000),(301800001/10000000),(463804729/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K32End35D2

namespace ClosedCusp.Dyadic247PriceJ5K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(113/480),(548030515079/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨119000000000000000000,6,2873,(-3/4)⟩,(61/512),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,11461331417450,(150349999/5000000),(300700001/10000000),(446548403/100000000)⟩) (.leaf ⟨⟨176000000000000000000,6,2943,(-1/2)⟩,(127/1024),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(459572751/100000000)⟩)) (.split (.leaf ⟨⟨203000000000000000000,6,3015,(-1/2)⟩,(127/1024),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,13721704977464,(151249999/5000000),(302500001/10000000),(460845677/100000000)⟩) (.leaf ⟨⟨234000000000000000000,6,3089,(-1/2)⟩,(507/4096),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,15164829287508,(151749999/5000000),(303500001/10000000),(1153789/250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K36End39D2

namespace ClosedCusp.Dyadic247PriceJ5K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(113/480),(227714460833333333333333725901/962490880000000000000001664000),(2182402017007/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨142000000000000000000,6,2873,(-1/2)⟩,(497/4096),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,13449997014417,(151149999/5000000),(302300001/10000000),(22247831/5000000)⟩) (.leaf ⟨⟨163000000000000000000,6,2943,(-1/2)⟩,(497/4096),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,14716640849087,(151599999/5000000),(303200001/10000000),(446219561/100000000)⟩)) (.split (.leaf ⟨⟨188000000000000000000,6,3015,(-1/2)⟩,(31/256),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,16264403478175,(152099999/5000000),(304200001/10000000),(446890607/100000000)⟩) (.leaf ⟨⟨217000000000000000000,6,3089,(-1/2)⟩,(31/256),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,17796092025625,(152549999/5000000),(305100001/10000000),(448153543/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K40End43D2

namespace ClosedCusp.Dyadic247PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(1086464979417/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨133000000000000000000,6,2873,(-1/2)⟩,(243/2048),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,15626667095943,(151899999/5000000),(303800001/10000000),(43266087/10000000)⟩) (.leaf ⟨⟨154000000000000000000,6,2943,(-1/2)⟩,(243/2048),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,17098297276404,(152349999/5000000),(304700001/10000000),(433914101/100000000)⟩)) (.split (.leaf ⟨⟨177000000000000000000,6,3015,(-1/2)⟩,(485/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,18896540898493,(152849999/5000000),(305700001/10000000),(434585811/100000000)⟩) (.leaf ⟨⟨204000000000000000000,6,3089,(-1/2)⟩,(121/1024),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,20676109102115,(153299999/5000000),(306600001/10000000),(108959751/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K0End3D2

namespace ClosedCusp.Dyadic247PriceJ6K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(191/800),(270855040997/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨123000000000000000000,6,2873,(-1/2)⟩,(475/4096),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,17619017951355,(152499999/5000000),(305000001/10000000),(105762253/25000000)⟩) (.leaf ⟨⟨142000000000000000000,6,2943,(-1/2)⟩,(475/4096),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,19278276346513,(152949999/5000000),(305900001/10000000),(212147241/50000000)⟩)) (.split (.leaf ⟨⟨163000000000000000000,6,3015,(-1/2)⟩,(475/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,21093794212517,(153399999/5000000),(306800001/10000000),(425539917/100000000)⟩) (.leaf ⟨⟨188000000000000000000,6,3089,(-1/2)⟩,(237/2048),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,23312247915547,(153899999/5000000),(307800001/10000000),(106553003/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K4End7D2

namespace ClosedCusp.Dyadic247PriceJ6K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(6/25),(1078979545139/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨114000000000000000000,6,2873,(-1/2)⟩,(29/256),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,20676109102115,(153299999/5000000),(306600001/10000000),(410332561/100000000)⟩) (.leaf ⟨⟨131000000000000000000,6,2943,(-1/2)⟩,(29/256),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,22623266866618,(153749999/5000000),(307500001/10000000),(411567077/100000000)⟩)) (.split (.leaf ⟨⟨151000000000000000000,6,3015,(-1/2)⟩,(463/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,25002576612850,(154249999/5000000),(308500001/10000000),(82447821/20000000)⟩) (.leaf ⟨⟨174000000000000000000,6,3089,(-1/2)⟩,(463/4096),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(206736769/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K8End11D2

namespace ClosedCusp.Dyadic247PriceJ6K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(193/800),(2149443107979/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨105000000000000000000,6,2873,(-1/2)⟩,(453/4096),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,24263638801145,(154099999/5000000),(308200001/10000000),(99461431/25000000)⟩) (.leaf ⟨⟨121000000000000000000,6,2943,(-1/2)⟩,(453/4096),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,26548649605325,(154549999/5000000),(309100001/10000000),(199534477/50000000)⟩)) (.split (.leaf ⟨⟨139000000000000000000,6,3015,(-1/2)⟩,(113/1024),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(199870219/50000000)⟩) (.leaf ⟨⟨160000000000000000000,6,3089,(-1/2)⟩,(113/1024),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,32103943853583,(310999999/10000000),(311000001/10000000),(200481783/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K12End15D2

namespace ClosedCusp.Dyadic247PriceJ6K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(97/400),(214102408493/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨97100000000000000000,6,2873,(-1/2)⟩,(221/2048),⟨281474976710656,2862,0,0,0,(710680253176419/50000000000000)⟩,0,28473643902962,(154899999/5000000),(309800001/10000000),(192793191/50000000)⟩) (.leaf ⟨⟨111000000000000000000,6,2943,(-1/2)⟩,(441/4096),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,31468243173196,(155399999/5000000),(310800001/10000000),(48282123/12500000)⟩)) (.split (.leaf ⟨⟨128000000000000000000,6,3015,(-1/2)⟩,(441/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,34431742433493,(155849999/5000000),(311700001/10000000),(193734259/50000000)⟩) (.leaf ⟨⟨148000000000000000000,6,3089,(-1/2)⟩,(441/4096),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,37674327113890,(156299999/5000000),(312600001/10000000),(48585003/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K16End19D2

namespace ClosedCusp.Dyadic247PriceJ6K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(39/160),(213253926777/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨89600000000000000000,6,2873,(-1/2)⟩,(215/2048),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,33414130656876,(155699999/5000000),(311400001/10000000),(373552457/100000000)⟩) (.leaf ⟨⟨103000000000000000000,6,2943,(-1/2)⟩,(429/4096),⟨281474976710656,2940,0,0,0,(712622049292203/50000000000000)⟩,0,36928325454759,(156199999/5000000),(312400001/10000000),(374221677/100000000)⟩)) (.split (.leaf ⟨⟨118000000000000000000,6,3015,(-1/2)⟩,(429/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,40406024052894,(156649999/5000000),(313300001/10000000),(187710637/50000000)⟩) (.leaf ⟨⟨136000000000000000000,6,3089,(-1/2)⟩,(107/1024),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,44655562698324,(157149999/5000000),(314300001/10000000),(47011337/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K20End23D2

namespace ClosedCusp.Dyadic247PriceJ6K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(39/160),(49/200),(106218106421/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨82700000000000000000,6,2873,(-1/2)⟩,(209/2048),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,39211845570585,(156499999/5000000),(313000001/10000000),(361741909/100000000)⟩) (.leaf ⟨⟨95100000000000000000,6,2943,(-1/2)⟩,(417/4096),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,43335791368684,(156999999/5000000),(314000001/10000000),(362409331/100000000)⟩)) (.split (.leaf ⟨⟨109000000000000000000,6,3015,(-1/2)⟩,(417/4096),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,47416908479628,(157449999/5000000),(314900001/10000000),(90899173/25000000)⟩) (.leaf ⟨⟨125000000000000000000,6,3089,(-1/2)⟩,(13/128),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,52403788276740,(157949999/5000000),(315900001/10000000),(364264263/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K24End27D2

namespace ClosedCusp.Dyadic247PriceJ6K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(49/200),(197/800),(2116608459709/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨76300000000000000000,5,2873,(-1/2)⟩,(407/4096),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,46015527048734,(314599999/10000000),(314600001/10000000),(350152731/100000000)⟩) (.leaf ⟨⟨112000000000000000000,6,2943,(-1/4)⟩,(427/4096),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,50855022274184,(157799999/5000000),(315600001/10000000),(361190273/100000000)⟩)) (.split (.leaf ⟨⟨100000000000000000000,6,3015,(-1/2)⟩,(203/2048),⟨281474976710656,3012,0,0,0,(142904504547181/10000000000000)⟩,0,55644257569668,(316499999/10000000),(316500001/10000000),(175996393/50000000)⟩) (.leaf ⟨⟨116000000000000000000,6,3089,(-1/2)⟩,(203/2048),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,61496415223907,(158749999/5000000),(317500001/10000000),(5510283/1562500)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K28End31D2

namespace ClosedCusp.Dyadic247PriceJ6K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79399559166666666666666803467/320830293333333333333333888000),(1054490276939/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨90600000000000000000,6,2873,(-1/4)⟩,(417/4096),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,53999721226107,(316199999/10000000),(316200001/10000000),(348991581/100000000)⟩) (.leaf ⟨⟨104000000000000000000,6,2943,(-1/4)⟩,(417/4096),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,59678921483285,(158599999/5000000),(317200001/10000000),(349648433/100000000)⟩)) (.split (.leaf ⟨⟨119000000000000000000,6,3015,(-1/4)⟩,(13/128),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,65955408445447,(159099999/5000000),(318200001/10000000),(350305507/100000000)⟩) (.leaf ⟨⟨107000000000000000000,6,3089,(-1/2)⟩,(395/4096),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,72166711792282,(159549999/5000000),(319100001/10000000),(341270311/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ6K32End35D2

namespace ClosedCusp.Dyadic247PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(2100359582319/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨85800000000000000000,6,2873,(-1/4)⟩,(407/4096),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,63369259889364,(317799999/10000000),(317800001/10000000),(168859123/50000000)⟩) (.leaf ⟨⟨98600000000000000000,6,2943,(-1/4)⟩,(203/2048),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,70033863129702,(159399999/5000000),(318800001/10000000),(169186319/50000000)⟩)) (.split (.leaf ⟨⟨113000000000000000000,6,3015,(-1/4)⟩,(203/2048),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,76629252025051,(319699999/10000000),(319700001/10000000),(339524229/100000000)⟩) (.leaf ⟨⟨130000000000000000000,6,3089,(-1/4)⟩,(203/2048),⟨140737488355328,3084,0,0,0,(1432935340154181/100000000000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(170089337/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K0End3D2

namespace ClosedCusp.Dyadic247PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(599/2400),(1049735741489/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨48000000000000000000,5,2873,(-3/4)⟩,(179/2048),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,70737715155705,(159449999/5000000),(318900001/10000000),(310363127/100000000)⟩) (.leaf ⟨⟨55100000000000000000,5,2943,(-3/4)⟩,(179/2048),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,78177265601205,(319899999/10000000),(319900001/10000000),(31102541/10000000)⟩)) (.split (.leaf ⟨⟨63300000000000000000,5,3015,(-3/4)⟩,(179/2048),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,85539553591230,(160399999/5000000),(320800001/10000000),(78040577/25000000)⟩) (.leaf ⟨⟨72800000000000000000,5,3089,(-3/4)⟩,(357/4096),⟨281474976710656,3084,0,0,0,(716614872756067/50000000000000)⟩,0,94535826974201,(160899999/5000000),(321800001/10000000),(78206139/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K4End7D2

namespace ClosedCusp.Dyadic247PriceJ7K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(599/2400),(301/1200),(1046104479037/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨44300000000000000000,5,2873,(-3/4)⟩,(173/2048),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,83011477724342,(160249999/5000000),(320500001/10000000),(299740817/100000000)⟩) (.leaf ⟨⟨50900000000000000000,5,2943,(-3/4)⟩,(345/4096),⟨140737488355328,2940,0,0,0,(178120761566551/12500000000000)⟩,0,91741871047428,(321499999/10000000),(321500001/10000000),(300399117/100000000)⟩)) (.split (.leaf ⟨⟨58400000000000000000,5,3015,(-3/4)⟩,(345/4096),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,101390447851464,(322499999/10000000),(322500001/10000000),(301057507/100000000)⟩) (.leaf ⟨⟨67100000000000000000,5,3089,(-3/4)⟩,(345/4096),⟨140737488355328,3084,0,0,0,(1432935340154181/100000000000000)⟩,0,110938820652426,(161699999/5000000),(323400001/10000000),(302180383/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K8End11D2

namespace ClosedCusp.Dyadic247PriceJ7K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(301/1200),(121/480),(2088958224839/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨40900000000000000000,5,2873,(-3/4)⟩,(341/4096),⟨140737488355328,2862,0,0,0,(355272571578173/25000000000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(294555573/100000000)⟩) (.leaf ⟨⟨53900000000000000000,5,3015,(-3/4)⟩,(85/1024),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,118982792768420,(162049999/5000000),(324100001/10000000),(295859307/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K12End15D2

namespace ClosedCusp.Dyadic247PriceJ7K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(121/480),(19/75),(2079491942089/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨48400000000000000000,5,2873,(-1/2)⟩,(351/4096),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,114317410732748,(323699999/10000000),(323700001/10000000),(293615511/100000000)⟩) (.leaf ⟨⟨63800000000000000000,5,3015,(-1/2)⟩,(175/2048),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,139627600774708,(325699999/10000000),(325700001/10000000),(147451371/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K16End19D2

namespace ClosedCusp.Dyadic247PriceJ7K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/75),(611/2400),(2073099274351/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨44700000000000000000,5,2873,(-1/2)⟩,(341/4096),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,134152724238516,(162649999/5000000),(325300001/10000000),(56671137/20000000)⟩) (.leaf ⟨⟨58900000000000000000,5,3015,(-1/2)⟩,(341/4096),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,163854507399624,(163649999/5000000),(327300001/10000000),(142317031/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K20End23D2

namespace ClosedCusp.Dyadic247PriceJ7K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(611/2400),(307/1200),(516688097219/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨41200000000000000000,5,2873,(-1/2)⟩,(83/1024),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,157429680267065,(326899999/10000000),(326900001/10000000),(136651813/50000000)⟩) (.leaf ⟨⟨54300000000000000000,5,3015,(-1/2)⟩,(331/4096),⟨140737488355328,3012,0,0,0,(1428759299269053/100000000000000)⟩,0,192285045694467,(328899999/10000000),(328900001/10000000),(274572493/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K24End27D2

namespace ClosedCusp.Dyadic247PriceJ7K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(307/1200),(617/2400),(2060222353283/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨38000000000000000000,5,2873,(-1/2)⟩,(319/4096),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,184745441210166,(328499999/10000000),(328500001/10000000),(131728811/50000000)⟩) (.leaf ⟨⟨50100000000000000000,5,3015,(-1/2)⟩,(319/4096),⟨70368744177664,3012,0,0,0,(178550959393387/12500000000000)⟩,0,225648591451613,(165249999/5000000),(330500001/10000000),(264716349/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K28End31D2

namespace ClosedCusp.Dyadic247PriceJ7K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(617/2400),(31/120),(2054140227209/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨35100000000000000000,5,2873,(-1/2)⟩,(155/2048),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,216800783626308,(330099999/10000000),(330100001/10000000),(253815973/100000000)⟩) (.leaf ⟨⟨46200000000000000000,5,3015,(-1/2)⟩,(309/4096),⟨70368744177664,3012,0,0,0,(178550959393387/12500000000000)⟩,0,267462370141205,(332199999/10000000),(332200001/10000000),(63661289/25000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ7K32End35D2

namespace ClosedCusp.Dyadic247PriceJ8K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(248682894166666666666667094901/962490880000000000000001664000),(623/2400),(2047952979613/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨32400000000000000000,5,2873,(-1/2)⟩,(75/1024),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,256975020602320,(331799999/10000000),(331800001/10000000),(121938153/50000000)⟩) (.leaf ⟨⟨42600000000000000000,5,3015,(-1/2)⟩,(299/4096),⟨70368744177664,3012,0,0,0,(178550959393387/12500000000000)⟩,0,313869998941941,(333799999/10000000),(333800001/10000000),(1960901/800000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ8K0End3D2

namespace ClosedCusp.Dyadic247PriceJ8K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(623/2400),(313/1200),(2042534001113/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨29900000000000000000,5,2873,(-1/2)⟩,(291/4096),⟨70368744177664,2862,0,0,0,(44398663500669/3125000000000)⟩,0,301562980250168,(333399999/10000000),(166700001/5000000),(117369271/50000000)⟩) (.leaf ⟨⟨39300000000000000000,5,3015,(-1/2)⟩,(145/2048),⟨70368744177664,3012,0,0,0,(178550959393387/12500000000000)⟩,0,368329855836554,(335399999/10000000),(335400001/10000000),(235963373/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ8K4End7D2

namespace ClosedCusp.Dyadic247PriceJ8K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(313/1200),(629/2400),(81483598927/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨35400000000000000000,5,2873,(-1/4)⟩,(151/2048),⟨35184372088832,2862,0,0,0,(355086867531717/25000000000000)⟩,0,353887435612259,(334999999/10000000),(335000001/10000000),(23404323/10000000)⟩) (.leaf ⟨⟨36300000000000000000,5,3015,(-1/2)⟩,(281/4096),⟨70368744177664,3012,0,0,0,(178550959393387/12500000000000)⟩,0,432239089935044,(336999999/10000000),(337000001/10000000),(56730359/25000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ8K8End11D2
