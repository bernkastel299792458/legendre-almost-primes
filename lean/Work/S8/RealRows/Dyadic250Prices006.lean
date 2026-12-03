import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ24K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(587/2400),(58894405833333333333333434819/240622720000000000000000416000),(1058665396343/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨147000000000000000000,6,3165,(-1/2)⟩,(411/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(359443603/100000000)⟩) (.leaf ⟨⟨177000000000000000000,6,3269,(-1/2)⟩,(205/2048),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,72891999303709,(159599999/5000000),(319200001/10000000),(11265683/3125000)⟩)) (.split (.leaf ⟨⟨213000000000000000000,6,3376,(-1/2)⟩,(409/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,83011477724342,(160249999/5000000),(320500001/10000000),(72312053/20000000)⟩) (.leaf ⟨⟨257000000000000000000,6,3486,(-1/2)⟩,(409/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,93595179779148,(160849999/5000000),(321700001/10000000),(90783051/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job24 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ24K4End4D2

namespace ClosedCusp.Dyadic250PriceJ25K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(58894405833333333333333434819/240622720000000000000000416000),(59/240),(2118951706991/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨137000000000000000000,6,3165,(-1/2)⟩,(409/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,65299141166273,(159049999/5000000),(318100001/10000000),(17897151/5000000)⟩) (.leaf ⟨⟨165000000000000000000,6,3269,(-1/2)⟩,(409/4096),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,74364515366873,(159699999/5000000),(319400001/10000000),(359000281/100000000)⟩)) (.split (.leaf ⟨⟨198000000000000000000,6,3376,(-1/2)⟩,(51/512),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(90014423/25000000)⟩) (.leaf ⟨⟨239000000000000000000,6,3486,(-1/2)⟩,(407/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,96445577359618,(321999999/10000000),(322000001/10000000),(18055763/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job25 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ25K0End3D2

namespace ClosedCusp.Dyadic250PriceJ25K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(59/240),(36444330833333333333333396129/148075520000000000000000256000),(131877797301/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨134000000000000000000,6,3165,(-1/2)⟩,(25/256),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,75111891171444,(319499999/10000000),(319500001/10000000),(347939151/100000000)⟩) (.leaf ⟨⟨208000000000000000000,6,3269,(-1/4)⟩,(105/1024),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,85539553591230,(160399999/5000000),(320800001/10000000),(179632271/50000000)⟩)) (.split (.leaf ⟨⟨250000000000000000000,6,3376,(-1/4)⟩,(419/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(90077753/25000000)⟩) (.leaf ⟨⟨301000000000000000000,6,3486,(-1/4)⟩,(209/2048),⟨281474976710656,3470,0,0,0,(1453223595852103/100000000000000)⟩,0,110938820652426,(161699999/5000000),(323400001/10000000),(90339413/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job25 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ25K4End4D2

namespace ClosedCusp.Dyadic250PriceJ26K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(36444330833333333333333396129/148075520000000000000000256000),(593/2400),(2110112788891/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨162000000000000000000,6,3165,(-1/4)⟩,(209/2048),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,78177265601205,(319899999/10000000),(319900001/10000000),(355403807/100000000)⟩) (.leaf ⟨⟨195000000000000000000,6,3269,(-1/4)⟩,(417/4096),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,89030488997359,(160599999/5000000),(321200001/10000000),(71289749/20000000)⟩)) (.split (.leaf ⟨⟨235000000000000000000,6,3376,(-1/4)⟩,(417/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,101390447851464,(322499999/10000000),(322500001/10000000),(357493823/100000000)⟩) (.leaf ⟨⟨283000000000000000000,6,3486,(-1/4)⟩,(13/128),⟨281474976710656,3470,0,0,0,(1453223595852103/100000000000000)⟩,0,114317410732748,(323699999/10000000),(323700001/10000000),(71809529/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job26 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ26K0End3D2

namespace ClosedCusp.Dyadic250PriceJ26K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(593/2400),(79399559166666666666666803467/320830293333333333333333888000),(420555768723/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨158000000000000000000,6,3165,(-1/4)⟩,(205/2048),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,89030488997359,(160599999/5000000),(321200001/10000000),(346261369/100000000)⟩) (.leaf ⟨⟨190000000000000000000,6,3269,(-1/4)⟩,(205/2048),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,100381596039095,(161199999/5000000),(322400001/10000000),(6956049/2000000)⟩)) (.split (.leaf ⟨⟨229000000000000000000,6,3376,(-1/4)⟩,(409/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,114317410732748,(323699999/10000000),(323700001/10000000),(34884221/10000000)⟩) (.leaf ⟨⟨276000000000000000000,6,3486,(-1/4)⟩,(51/512),⟨281474976710656,3470,0,0,0,(1453223595852103/100000000000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(3498821/1000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job26 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ26K4End4D2

namespace ClosedCusp.Dyadic250PriceJ27K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(79399559166666666666666803467/320830293333333333333333888000),(149/600),(525430541041/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨149000000000000000000,6,3165,(-1/4)⟩,(407/4096),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,93595179779148,(160849999/5000000),(321700001/10000000),(342709131/100000000)⟩) (.leaf ⟨⟨180000000000000000000,6,3269,(-1/4)⟩,(203/2048),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,106588847274864,(161499999/5000000),(323000001/10000000),(34374681/10000000)⟩)) (.split (.leaf ⟨⟨216000000000000000000,6,3376,(-1/4)⟩,(203/2048),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(86320577/25000000)⟩) (.leaf ⟨⟨261000000000000000000,6,3486,(-1/4)⟩,(405/4096),⟨281474976710656,3470,0,0,0,(1453223595852103/100000000000000)⟩,0,136862789036373,(162749999/5000000),(325500001/10000000),(13852797/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job27 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ27K0End3D2

namespace ClosedCusp.Dyadic250PriceJ27K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(479018409166666666666667491927/1924981760000000000000003328000),(2100277819933/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨144000000000000000000,6,3165,(-1/4)⟩,(405/4096),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,104478246688118,(161399999/5000000),(322800001/10000000),(13699429/4000000)⟩) (.leaf ⟨⟨209000000000000000000,6,3376,(-1/4)⟩,(101/1024),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,135500981531909,(162699999/5000000),(325400001/10000000),(8613613/2500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job27 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ27K4End5D2

namespace ClosedCusp.Dyadic250PriceJ28K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(479018409166666666666667491927/1924981760000000000000003328000),(1/4),(1048653194467/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨81400000000000000000,6,3165,(-3/4)⟩,(353/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,110938820652426,(161699999/5000000),(323400001/10000000),(155578207/50000000)⟩) (.leaf ⟨⟨98000000000000000000,6,3269,(-3/4)⟩,(11/128),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,126340277771542,(162349999/5000000),(324700001/10000000),(312193531/100000000)⟩)) (.split (.leaf ⟨⟨117000000000000000000,6,3376,(-3/4)⟩,(11/128),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,143879894283349,(162999999/5000000),(326000001/10000000),(156615329/50000000)⟩) (.leaf ⟨⟨141000000000000000000,6,3486,(-3/4)⟩,(351/4096),⟨281474976710656,3470,0,0,0,(1453223595852103/100000000000000)⟩,0,163854507399624,(163649999/5000000),(327300001/10000000),(62853559/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job28 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ28K0End3D2
