import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ29K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(120409865833333333333333540763/481245440000000000000000832000),(201/800),(522684242079/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨123000000000000000000,6,3165,(-1/4)⟩,(97/1024),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,132817882329341,(162599999/5000000),(325200001/10000000),(325846557/100000000)⟩) (.leaf ⟨⟨179000000000000000000,6,3376,(-1/4)⟩,(387/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,172255507640156,(163899999/5000000),(327800001/10000000),(163941669/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job29 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ29K0End3D2

namespace ClosedCusp.Dyadic250PriceJ29K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(201/800),(53806724166666666666666759353/213886862222222222222222592000),(2086105537481/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨73500000000000000000,6,3165,(-3/4)⟩,(339/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,152776930063142,(163299999/5000000),(326600001/10000000),(297330653/100000000)⟩) (.leaf ⟨⟨106000000000000000000,6,3376,(-3/4)⟩,(169/2048),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(74841777/25000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job29 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ29K4End4D2

namespace ClosedCusp.Dyadic250PriceJ30K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(53806724166666666666666759353/213886862222222222222222592000),(101/400),(2086244184813/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨69200000000000000000,6,3165,(-3/4)⟩,(21/256),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,159011874857757,(326999999/10000000),(327000001/10000000),(18420093/6250000)⟩) (.leaf ⟨⟨100000000000000000000,6,3376,(-3/4)⟩,(335/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,206227284640157,(329599999/10000000),(329600001/10000000),(296753343/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job30 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ30K0End3D2

namespace ClosedCusp.Dyadic250PriceJ30K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(101/400),(243440785833333333333333752651/962490880000000000000001664000),(1038566837501/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨86400000000000000000,6,3165,(-1/2)⟩,(349/4096),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,179285388265854,(328199999/10000000),(328200001/10000000),(296352521/100000000)⟩) (.leaf ⟨⟨124000000000000000000,6,3376,(-1/2)⟩,(87/1024),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,232520614141540,(330799999/10000000),(330800001/10000000),(37295713/12500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job30 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ30K4End5D2

namespace ClosedCusp.Dyadic250PriceJ31K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(243440785833333333333333752651/962490880000000000000001664000),(61/240),(2076150543437/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨102000000000000000000,6,3165,(-1/4)⟩,(183/2048),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,190371777522259,(328799999/10000000),(328800001/10000000),(9437107/3125000)⟩) (.leaf ⟨⟨147000000000000000000,6,3376,(-1/4)⟩,(365/4096),⟨140737488355328,3374,0,0,0,(289659221023917/20000000000000)⟩,0,246898885920660,(331399999/10000000),(331400001/10000000),(303989107/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job31 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ31K0End3D2

namespace ClosedCusp.Dyadic250PriceJ31K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(61/240),(489502625833333333333334176427/1924981760000000000000003328000),(2067593747603/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨79100000000000000000,6,3165,(-1/2)⟩,(21/256),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,223403350452404,(330399999/10000000),(330400001/10000000),(141199059/50000000)⟩) (.leaf ⟨⟨114000000000000000000,6,3376,(-1/2)⟩,(335/4096),⟨281474976710656,3374,0,0,0,(724311806102649/50000000000000)⟩,0,289738526663660,(332999999/10000000),(333000001/10000000),(56877377/20000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job31 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ31K4End4D2

namespace ClosedCusp.Dyadic250PriceJ32K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(489502625833333333333334176427/1924981760000000000000003328000),(613/2400),(2068821955739/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨94400000000000000000,6,3165,(-1/4)⟩,(89/1024),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,225648591451613,(165249999/5000000),(330500001/10000000),(145448693/50000000)⟩) (.leaf ⟨⟨136000000000000000000,6,3376,(-1/4)⟩,(177/2048),⟨140737488355328,3374,0,0,0,(289659221023917/20000000000000)⟩,0,295591633159645,(333199999/10000000),(333200001/10000000),(36553757/12500000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job32 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ32K0End3D2

namespace ClosedCusp.Dyadic250PriceJ32K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(613/2400),(2563144166666666666666671081/10025946666666666666666684000),(257669936553/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨72400000000000000000,6,3165,(-1/2)⟩,(81/1024),⟨140737488355328,3164,0,0,0,(1435661265722261/100000000000000)⟩,0,262166260371891,(331999999/10000000),(332000001/10000000),(272400611/100000000)⟩) (.leaf ⟨⟨104000000000000000000,6,3376,(-1/2)⟩,(323/4096),⟨140737488355328,3374,0,0,0,(289659221023917/20000000000000)⟩,0,340011310784957,(334599999/10000000),(334600001/10000000),(274370011/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job32 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ32K4End5D2
