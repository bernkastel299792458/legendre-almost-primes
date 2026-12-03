import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ6K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(39/160),(212995736647/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11500000000000000000,5,2015,(-1/2)⟩,(433/4096),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,8322634772363,(148749999/5000000),(297500001/10000000),(35568359/10000000)⟩) (.leaf ⟨⟨12000000000000000000,5,2031,(-1/2)⟩,(27/256),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,8662287940744,(148949999/5000000),(297900001/10000000),(355554003/100000000)⟩)) (.split (.leaf ⟨⟨12600000000000000000,5,2048,(-1/2)⟩,(27/256),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,8926093882951,(149099999/5000000),(298200001/10000000),(355954031/100000000)⟩) (.leaf ⟨⟨13200000000000000000,5,2064,(-1/2)⟩,(27/256),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,9197933912181,(149249999/5000000),(298500001/10000000),(356354057/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K20End23D2

namespace ClosedCusp.Dyadic236PriceJ6K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(39/160),(49/200),(2121628619201/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨10600000000000000000,5,2015,(-1/2)⟩,(105/1024),⟨35184372088832,2012,0,0,0,(678753905448991/50000000000000)⟩,0,9766702380663,(149549999/5000000),(299100001/10000000),(344050707/100000000)⟩) (.leaf ⟨⟨11100000000000000000,5,2031,(-1/2)⟩,(105/1024),⟨35184372088832,2030,0,0,0,(10876029211943/800000000000)⟩,0,10064142749929,(149699999/5000000),(299400001/10000000),(5381979/1562500)⟩)) (.split (.leaf ⟨⟨11700000000000000000,5,2048,(-1/2)⟩,(105/1024),⟨35184372088832,2040,0,0,0,(680082374668633/50000000000000)⟩,0,10370641527020,(149849999/5000000),(299700001/10000000),(344842603/100000000)⟩) (.leaf ⟨⟨12200000000000000000,5,2064,(-1/2)⟩,(105/1024),⟨35184372088832,2064,0,0,0,(680736357728251/50000000000000)⟩,0,10686474581524,(149999999/5000000),(300000001/10000000),(86309637/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K24End27D2

namespace ClosedCusp.Dyadic236PriceJ6K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(49/200),(197/800),(2113807085249/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12600000000000000000,5,2015,(-1/4)⟩,(431/4096),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,11347289264390,(150299999/5000000),(300600001/10000000),(343519323/100000000)⟩) (.leaf ⟨⟨13200000000000000000,5,2031,(-1/4)⟩,(431/4096),⟨17592186044416,2030,0,0,0,(1698981352967/125000000000)⟩,0,11692865670573,(150449999/5000000),(300900001/10000000),(21494483/6250000)⟩)) (.split (.leaf ⟨⟨13900000000000000000,5,2048,(-1/4)⟩,(215/2048),⟨17592186044416,2040,0,0,0,(1359844714821587/100000000000000)⟩,0,12170060571117,(150649999/5000000),(301300001/10000000),(343787069/100000000)⟩) (.leaf ⟨⟨14500000000000000000,5,2064,(-1/4)⟩,(215/2048),⟨17592186044416,2064,0,0,0,(1361149158059853/100000000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(172089717/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K28End31D2

namespace ClosedCusp.Dyadic236PriceJ6K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79399559166666666666666803467/320830293333333333333333888000),(2106205604549/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11700000000000000000,5,2015,(-1/4)⟩,(421/4096),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,13183669229512,(151049999/5000000),(302100001/10000000),(166328691/50000000)⟩) (.leaf ⟨⟨12300000000000000000,5,2031,(-1/4)⟩,(105/1024),⟨17592186044416,2030,0,0,0,(1698981352967/125000000000)⟩,0,13721704977464,(151249999/5000000),(302500001/10000000),(41567341/12500000)⟩)) (.split (.leaf ⟨⟨12900000000000000000,5,2048,(-1/4)⟩,(105/1024),⟨17592186044416,2040,0,0,0,(1359844714821587/100000000000000)⟩,0,14139593107601,(151399999/5000000),(302800001/10000000),(166463473/50000000)⟩) (.leaf ⟨⟨13500000000000000000,5,2064,(-1/4)⟩,(105/1024),⟨17592186044416,2064,0,0,0,(1361149158059853/100000000000000)⟩,0,14570207825985,(151549999/5000000),(303100001/10000000),(333315163/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ6K32End35D2

namespace ClosedCusp.Dyadic236PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(2097599338677/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11100000000000000000,5,2015,(-1/4)⟩,(411/4096),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,15471179160392,(151849999/5000000),(303700001/10000000),(40193353/12500000)⟩) (.leaf ⟨⟨11600000000000000000,5,2031,(-1/4)⟩,(205/2048),⟨17592186044416,2030,0,0,0,(1698981352967/125000000000)⟩,0,15942346711433,(151999999/5000000),(304000001/10000000),(40241357/12500000)⟩)) (.split (.leaf ⟨⟨12200000000000000000,5,2048,(-1/4)⟩,(205/2048),⟨17592186044416,2040,0,0,0,(1359844714821587/100000000000000)⟩,0,16427863450655,(152149999/5000000),(304300001/10000000),(40289361/12500000)⟩) (.leaf ⟨⟨12800000000000000000,5,2064,(-1/4)⟩,(205/2048),⟨17592186044416,2064,0,0,0,(1361149158059853/100000000000000)⟩,0,16928166375897,(152299999/5000000),(304600001/10000000),(8067473/2500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ7K0End3D2

namespace ClosedCusp.Dyadic236PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(599/2400),(2094794649661/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨10300000000000000000,5,2015,(-1/4)⟩,(101/1024),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,17098297276404,(152349999/5000000),(304700001/10000000),(316366149/100000000)⟩) (.leaf ⟨⟨11300000000000000000,5,2048,(-1/4)⟩,(101/1024),⟨17592186044416,2040,0,0,0,(1359844714821587/100000000000000)⟩,0,18338063714460,(305399999/10000000),(305400001/10000000),(3166373/1000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ7K4End7D2

namespace ClosedCusp.Dyadic236PriceJ7K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(599/2400),(301/1200),(417463565909/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨9570000000000000000,5,2015,(-1/4)⟩,(49/512),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,19865387268073,(153099999/5000000),(306200001/10000000),(2448127/800000)⟩) (.leaf ⟨⟨10400000000000000000,5,2048,(-1/4)⟩,(49/512),⟨17592186044416,2040,0,0,0,(1359844714821587/100000000000000)⟩,0,21305790368792,(153449999/5000000),(306900001/10000000),(6125763/2000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ7K8End11D2

namespace ClosedCusp.Dyadic236PriceJ7K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(301/1200),(121/480),(2082819693547/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨8860000000000000000,5,2015,(-1/4)⟩,(193/2048),⟨17592186044416,2012,0,0,0,(339298410651033/25000000000000)⟩,0,23312247915547,(153899999/5000000),(307800001/10000000),(298974667/100000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ7K12End15D2
