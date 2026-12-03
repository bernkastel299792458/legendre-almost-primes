import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(155432306673/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨97000000000000000000,6,3165,(-7/2)⟩,(9665/65536),⟨36028797018963968,3164,0,0,0,(359236754471947/25000000000000)⟩,0,322703570371,(132499999/5000000),(265000001/10000000),(686686939/100000000)⟩) (.leaf ⟨⟨118000000000000000000,6,3269,(-7/2)⟩,(9665/65536),⟨36028797018963968,3260,0,0,0,(721603463391881/50000000000000)⟩,0,360226918864,(133049999/5000000),(266100001/10000000),(172369591/25000000)⟩)) (.split (.leaf ⟨⟨143000000000000000000,6,3376,(-7/2)⟩,(151/1024),⟨36028797018963968,3374,0,0,0,(72485416598119/5000000000000)⟩,0,402113409916,(133599999/5000000),(267200001/10000000),(138453947/20000000)⟩) (.leaf ⟨⟨175000000000000000000,6,3486,(-7/2)⟩,(9675/65536),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,444404046408,(134099999/5000000),(268200001/10000000),(347934361/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ4K0End3D2

namespace ClosedCusp.Dyadic250PriceJ4K8End8D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33/160),(33147144166666666666666723921/160415146666666666666666944000),(2456851468271/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨112000000000000000000,6,3165,(-13/4)⟩,(593/4096),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,439982152264,(134049999/5000000),(268100001/10000000),(667649577/100000000)⟩) (.leaf ⟨⟨136000000000000000000,6,3269,(-13/4)⟩,(9499/65536),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,486255479154,(134549999/5000000),(269100001/10000000),(671195953/100000000)⟩)) (.split (.leaf ⟨⟨165000000000000000000,6,3376,(-13/4)⟩,(297/2048),⟨36028797018963968,3374,0,0,0,(72485416598119/5000000000000)⟩,0,542796328020,(135099999/5000000),(270200001/10000000),(134790431/20000000)⟩) (.leaf ⟨⟨201000000000000000000,6,3486,(-13/4)⟩,(4753/32768),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,605911637695,(135649999/5000000),(271300001/10000000),(6767083/1000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ4K8End8D2

namespace ClosedCusp.Dyadic250PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33147144166666666666666723921/160415146666666666666666944000),(83/400),(2454279190663/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨105000000000000000000,6,3165,(-13/4)⟩,(147/1024),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,462540519596,(134299999/5000000),(268600001/10000000),(66225621/10000000)⟩) (.leaf ⟨⟨128000000000000000000,6,3269,(-13/4)⟩,(589/4096),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,511186330689,(134799999/5000000),(269600001/10000000),(66579239/10000000)⟩)) (.split (.leaf ⟨⟨156000000000000000000,6,3376,(-13/4)⟩,(589/4096),⟨36028797018963968,3374,0,0,0,(72485416598119/5000000000000)⟩,0,570626090867,(135349999/5000000),(270700001/10000000),(668542767/100000000)⟩) (.leaf ⟨⟨190000000000000000000,6,3486,(-13/4)⟩,(9427/65536),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,636977391666,(135899999/5000000),(271800001/10000000),(671293087/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ5K0End3D2

namespace ClosedCusp.Dyadic250PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(2445564225479/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨97600000000000000000,6,3165,(-13/4)⟩,(577/4096),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,516323838724,(134849999/5000000),(269700001/10000000),(130080693/20000000)⟩) (.leaf ⟨⟨118000000000000000000,6,3269,(-13/4)⟩,(9235/65536),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,576360978423,(135399999/5000000),(270800001/10000000),(65314047/10000000)⟩)) (.split (.leaf ⟨⟨144000000000000000000,6,3376,(-13/4)⟩,(9239/65536),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,643379120881,(135949999/5000000),(271900001/10000000),(32793871/5000000)⟩) (.leaf ⟨⟨175000000000000000000,6,3486,(-13/4)⟩,(9253/65536),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,711043893695,(136449999/5000000),(272900001/10000000),(82423823/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ5K4End7D2

namespace ClosedCusp.Dyadic250PriceJ5K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(201503919166666666666667014651/962490880000000000000001664000),(1214708411987/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨93800000000000000000,6,3165,(-13/4)⟩,(8979/65536),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,605911637695,(135649999/5000000),(271300001/10000000),(316721631/50000000)⟩) (.leaf ⟨⟨114000000000000000000,6,3269,(-13/4)⟩,(8983/65536),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,676365873795,(136199999/5000000),(272400001/10000000),(39760023/6250000)⟩)) (.split (.leaf ⟨⟨138000000000000000000,6,3376,(-13/4)⟩,(281/2048),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,755012392524,(136749999/5000000),(273500001/10000000),(638877427/100000000)⟩) (.leaf ⟨⟨168000000000000000000,6,3486,(-13/4)⟩,(8993/65536),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,842803776699,(137299999/5000000),(274600001/10000000),(320797219/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ5K8End9D2

namespace ClosedCusp.Dyadic250PriceJ6K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(201503919166666666666667014651/962490880000000000000001664000),(101/480),(1212189636669/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨87600000000000000000,6,3165,(-13/4)⟩,(8855/65536),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(9767759/1562500)⟩) (.leaf ⟨⟨106000000000000000000,6,3269,(-13/4)⟩,(277/2048),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,732698404098,(136599999/5000000),(273200001/10000000),(627843773/100000000)⟩)) (.split (.leaf ⟨⟨129000000000000000000,6,3376,(-13/4)⟩,(8865/65536),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,817895160755,(137149999/5000000),(274300001/10000000),(630550929/100000000)⟩) (.leaf ⟨⟨157000000000000000000,6,3486,(-13/4)⟩,(4435/32768),⟨36028797018963968,3470,0,0,0,(363586425072983/25000000000000)⟩,0,912998431886,(137699999/5000000),(275400001/10000000),(633258043/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ6K0End3D2

namespace ClosedCusp.Dyadic250PriceJ6K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(101/480),(127/600),(603484427849/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨80700000000000000000,6,3165,(-13/4)⟩,(2165/16384),⟨18014398509481984,3164,0,0,0,(718439968153141/50000000000000)⟩,0,755012392524,(136749999/5000000),(273500001/10000000),(610772851/100000000)⟩) (.leaf ⟨⟨98100000000000000000,6,3269,(-13/4)⟩,(4331/32768),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,842803776699,(137299999/5000000),(274600001/10000000),(613462367/100000000)⟩)) (.split (.leaf ⟨⟨119000000000000000000,6,3376,(-13/4)⟩,(8665/65536),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,940803373629,(137849999/5000000),(275700001/10000000),(123230371/20000000)⟩) (.leaf ⟨⟨144000000000000000000,6,3486,(-13/4)⟩,(271/2048),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1050198174596,(138399999/5000000),(276800001/10000000),(309420657/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ6K4End7D2

namespace ClosedCusp.Dyadic250PriceJ6K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(127/600),(12757810833333333333333355361/60155680000000000000000104000),(599426478587/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨100000000000000000000,6,3165,(-3)⟩,(547/4096),⟨9007199254740992,3164,0,0,0,(718398141603569/50000000000000)⟩,0,886015250360,(137549999/5000000),(275100001/10000000),(608262681/100000000)⟩) (.leaf ⟨⟨122000000000000000000,6,3269,(-3)⟩,(547/4096),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,989039394069,(138099999/5000000),(276200001/10000000),(610933173/100000000)⟩)) (.split (.leaf ⟨⟨149000000000000000000,6,3376,(-3)⟩,(8757/65536),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,1104042986419,(138649999/5000000),(277300001/10000000),(306801819/50000000)⟩) (.leaf ⟨⟨181000000000000000000,6,3486,(-3)⟩,(137/1024),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1232418974584,(139199999/5000000),(278400001/10000000),(308137039/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ6K8End9D2
