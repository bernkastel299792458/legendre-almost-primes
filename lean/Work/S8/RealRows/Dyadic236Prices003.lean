import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ5K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(281/1200),(274831625383/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20700000000000000000,5,2015,(-1/2)⟩,(261/2048),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,2583070697568,(142899999/5000000),(285800001/10000000),(224568503/50000000)⟩) (.leaf ⟨⟨21700000000000000000,5,2031,(-1/2)⟩,(261/2048),⟨70368744177664,2030,0,0,0,(679879633103187/50000000000000)⟩,0,2661736911831,(143049999/5000000),(286100001/10000000),(449564797/100000000)⟩)) (.split (.leaf ⟨⟨17700000000000000000,5,2048,(-3/4)⟩,(501/4096),⟨70368744177664,2040,0,0,0,(1360421574309589/100000000000000)⟩,0,2742798868988,(143199999/5000000),(286400001/10000000),(109521279/25000000)⟩) (.leaf ⟨⟨18600000000000000000,5,2064,(-3/4)⟩,(501/4096),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,2826329530271,(143349999/5000000),(286700001/10000000),(43851341/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K32End35D2

namespace ClosedCusp.Dyadic236PriceJ5K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(113/480),(2189204748233/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14900000000000000000,5,2015,(-3/4)⟩,(489/4096),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,3001099987822,(143649999/5000000),(287300001/10000000),(424629463/100000000)⟩) (.leaf ⟨⟨15600000000000000000,5,2031,(-3/4)⟩,(489/4096),⟨70368744177664,2030,0,0,0,(679879633103187/50000000000000)⟩,0,3092497089300,(287599999/10000000),(287600001/10000000),(212527193/50000000)⟩)) (.split (.leaf ⟨⟨16400000000000000000,5,2048,(-3/4)⟩,(489/4096),⟨70368744177664,2040,0,0,0,(1360421574309589/100000000000000)⟩,0,3186677646907,(143949999/5000000),(287900001/10000000),(425479317/100000000)⟩) (.leaf ⟨⟨22100000000000000000,5,2064,(-1/2)⟩,(255/2048),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,3283726429503,(144099999/5000000),(288200001/10000000),(218818681/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K36End39D2

namespace ClosedCusp.Dyadic236PriceJ5K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(113/480),(227714460833333333333333725901/962490880000000000000001664000),(435848270453/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨17800000000000000000,5,2015,(-1/2)⟩,(499/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,3521823460643,(144449999/5000000),(288900001/10000000),(2645123/625000)⟩) (.leaf ⟨⟨18700000000000000000,5,2031,(-1/2)⟩,(499/4096),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,3629078952804,(144599999/5000000),(289200001/10000000),(4236409/1000000)⟩)) (.split (.leaf ⟨⟨19600000000000000000,5,2048,(-1/2)⟩,(499/4096),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,3739600860992,(144749999/5000000),(289500001/10000000),(84812423/20000000)⟩) (.leaf ⟨⟨20500000000000000000,5,2064,(-1/2)⟩,(499/4096),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,3853488662385,(144899999/5000000),(289800001/10000000),(212241663/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K40End43D2

namespace ClosedCusp.Dyadic236PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(2169891164301/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16800000000000000000,5,2015,(-1/2)⟩,(61/512),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,4051061250979,(145149999/5000000),(290300001/10000000),(1608187/390625)⟩) (.leaf ⟨⟨17700000000000000000,5,2031,(-1/2)⟩,(61/512),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,4174434433394,(145299999/5000000),(290600001/10000000),(51514229/12500000)⟩)) (.split (.leaf ⟨⟨18500000000000000000,5,2048,(-1/2)⟩,(61/512),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,4301564888583,(145449999/5000000),(290900001/10000000),(412531789/100000000)⟩) (.leaf ⟨⟨19400000000000000000,5,2064,(-1/2)⟩,(61/512),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,4432567042535,(145599999/5000000),(291200001/10000000),(412949741/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K0End3D2

namespace ClosedCusp.Dyadic236PriceJ6K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(191/800),(2163770794961/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15600000000000000000,5,2015,(-1/2)⟩,(477/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,4522110836553,(145699999/5000000),(291400001/10000000),(40280071/10000000)⟩) (.leaf ⟨⟨16400000000000000000,5,2031,(-1/2)⟩,(477/4096),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,4659829614566,(145849999/5000000),(291700001/10000000),(40321607/10000000)⟩)) (.split (.leaf ⟨⟨17100000000000000000,5,2048,(-1/2)⟩,(477/4096),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,4801742553781,(145999999/5000000),(292000001/10000000),(201815713/50000000)⟩) (.leaf ⟨⟨18000000000000000000,5,2064,(-1/2)⟩,(477/4096),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,4947977385421,(146149999/5000000),(292300001/10000000),(404046777/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K4End7D2

namespace ClosedCusp.Dyadic236PriceJ6K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(6/25),(538801877483/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14400000000000000000,5,2015,(-1/2)⟩,(467/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,5253943219320,(146449999/5000000),(292900001/10000000),(390836457/100000000)⟩) (.leaf ⟨⟨15100000000000000000,5,2031,(-1/2)⟩,(233/2048),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,5468360709663,(146649999/5000000),(293300001/10000000),(390686459/100000000)⟩)) (.split (.leaf ⟨⟨15900000000000000000,5,2048,(-1/2)⟩,(233/2048),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,5634897086566,(146799999/5000000),(293600001/10000000),(97774537/25000000)⟩) (.leaf ⟨⟨16600000000000000000,5,2064,(-1/2)⟩,(233/2048),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,5806505251213,(146949999/5000000),(293900001/10000000),(48938729/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K8End11D2

namespace ClosedCusp.Dyadic236PriceJ6K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(193/800),(1073233499591/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13400000000000000000,5,2015,(-1/2)⟩,(455/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,6165559483446,(147249999/5000000),(294500001/10000000),(37853409/10000000)⟩) (.leaf ⟨⟨14000000000000000000,5,2031,(-1/2)⟩,(455/4096),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,6353328724077,(147399999/5000000),(294800001/10000000),(378942007/100000000)⟩)) (.split (.leaf ⟨⟨14700000000000000000,5,2048,(-1/2)⟩,(455/4096),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,6546816389422,(147549999/5000000),(295100001/10000000),(2370937/625000)⟩) (.leaf ⟨⟨15400000000000000000,5,2064,(-1/2)⟩,(455/4096),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,6746196631441,(147699999/5000000),(295400001/10000000),(379757829/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K12End15D2

namespace ClosedCusp.Dyadic236PriceJ6K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(97/400),(1069140600641/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12400000000000000000,5,2015,(-1/2)⟩,(445/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,7163358133446,(147999999/5000000),(296000001/10000000),(183502163/50000000)⟩) (.leaf ⟨⟨13000000000000000000,5,2031,(-1/2)⟩,(445/4096),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,7381514866942,(148149999/5000000),(296300001/10000000),(91852091/25000000)⟩)) (.split (.leaf ⟨⟨13600000000000000000,5,2048,(-1/2)⟩,(111/1024),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,7606315462086,(148299999/5000000),(296600001/10000000),(367812399/100000000)⟩) (.leaf ⟨⟨14300000000000000000,5,2064,(-1/2)⟩,(111/1024),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,7916735084845,(148499999/5000000),(297000001/10000000),(91919087/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K16End19D2
