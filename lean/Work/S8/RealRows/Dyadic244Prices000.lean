import S8.RealRows.ActualS8Row244
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle244

namespace ClosedCusp.Dyadic244PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(248464138707/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨29800000000000000000,5,2608,(-7/2)⟩,(9593/65536),⟨9007199254740992,2594,0,0,0,(1402516391356657/100000000000000)⟩,0,171869275735,(129349999/5000000),(258700001/10000000),(664606379/100000000)⟩) (.leaf ⟨⟨34500000000000000000,5,2672,(-7/2)⟩,(2399/16384),⟨9007199254740992,2672,0,0,0,(703644945303249/50000000000000)⟩,0,186183763734,(129749999/5000000),(259500001/10000000),(666901333/100000000)⟩)) (.split (.leaf ⟨⟨51400000000000000000,5,2737,(-13/4)⟩,(9899/65536),⟨9007199254740992,2732,0,0,0,(141353384562439/10000000000000)⟩,0,201690463464,(130149999/5000000),(260300001/10000000),(684031999/100000000)⟩) (.leaf ⟨⟨46400000000000000000,5,2804,(-7/2)⟩,(9601/65536),⟨18014398509481984,2804,0,0,0,(1418690627190097/100000000000000)⟩,0,218488670744,(130549999/5000000),(261100001/10000000),(671491233/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K0End3D2

namespace ClosedCusp.Dyadic244PriceJ4K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(41/200),(33/160),(1236008072867/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨35300000000000000000,5,2608,(-13/4)⟩,(151/1024),⟨9007199254740992,2594,0,0,0,(1402516391356657/100000000000000)⟩,0,197696724706,(130049999/5000000),(260100001/10000000),(332014451/50000000)⟩) (.leaf ⟨⟨40900000000000000000,5,2672,(-13/4)⟩,(9665/65536),⟨9007199254740992,2672,0,0,0,(703644945303249/50000000000000)⟩,0,214162305196,(130449999/5000000),(260900001/10000000),(666310679/100000000)⟩)) (.split (.leaf ⟨⟨47400000000000000000,5,2737,(-13/4)⟩,(4835/32768),⟨9007199254740992,2732,0,0,0,(141353384562439/10000000000000)⟩,0,231999255603,(130849999/5000000),(261700001/10000000),(334296227/50000000)⟩) (.leaf ⟨⟨55000000000000000000,5,2804,(-13/4)⟩,(4837/32768),⟨9007199254740992,2804,0,0,0,(28372381042449/2000000000000)⟩,0,251321793304,(131249999/5000000),(262500001/10000000),(670874227/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K4End7D2

namespace ClosedCusp.Dyadic244PriceJ4K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33/160),(83/400),(2457895427891/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨32600000000000000000,5,2608,(-13/4)⟩,(4705/32768),⟨9007199254740992,2594,0,0,0,(1402516391356657/100000000000000)⟩,0,229690824439,(130799999/5000000),(261600001/10000000),(647464889/100000000)⟩) (.leaf ⟨⟨37800000000000000000,5,2672,(-13/4)⟩,(9415/65536),⟨9007199254740992,2672,0,0,0,(703644945303249/50000000000000)⟩,0,248821099679,(131199999/5000000),(262400001/10000000),(129945833/20000000)⟩)) (.split (.leaf ⟨⟨43800000000000000000,5,2737,(-13/4)⟩,(589/4096),⟨9007199254740992,2732,0,0,0,(141353384562439/10000000000000)⟩,0,269544679447,(131599999/5000000),(263200001/10000000),(325996727/50000000)⟩) (.leaf ⟨⟨50700000000000000000,5,2804,(-13/4)⟩,(9415/65536),⟨9007199254740992,2804,0,0,0,(28372381042449/2000000000000)⟩,0,294928856560,(132049999/5000000),(264100001/10000000),(163367603/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K8End11D2

namespace ClosedCusp.Dyadic244PriceJ4K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(61089495363/25000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨30100000000000000000,5,2608,(-13/4)⟩,(143/1024),⟨4503599627370496,2594,0,0,0,(1402438820793663/100000000000000)⟩,0,269544679447,(131599999/5000000),(263200001/10000000),(630392549/100000000)⟩) (.leaf ⟨⟨34900000000000000000,5,2672,(-13/4)⟩,(9157/65536),⟨9007199254740992,2672,0,0,0,(703644945303249/50000000000000)⟩,0,291994265405,(131999999/5000000),(264000001/10000000),(316319349/50000000)⟩)) (.split (.leaf ⟨⟨40400000000000000000,5,2737,(-13/4)⟩,(573/4096),⟨9007199254740992,2732,0,0,0,(141353384562439/10000000000000)⟩,0,316313611549,(132399999/5000000),(264800001/10000000),(317442439/50000000)⟩) (.leaf ⟨⟨46800000000000000000,5,2804,(-13/4)⟩,(4579/32768),⟨9007199254740992,2804,0,0,0,(28372381042449/2000000000000)⟩,0,346102219343,(132849999/5000000),(265700001/10000000),(636357859/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K12End15D2

namespace ClosedCusp.Dyadic244PriceJ4K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(21/100),(97197547279/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨27800000000000000000,5,2608,(-13/4)⟩,(557/4096),⟨4503599627370496,2594,0,0,0,(1402438820793663/100000000000000)⟩,0,316313611549,(132399999/5000000),(264800001/10000000),(306804769/50000000)⟩) (.leaf ⟨⟨32200000000000000000,5,2672,(-13/4)⟩,(557/4096),⟨4503599627370496,2672,0,0,0,(1407208902982259/100000000000000)⟩,0,342658444720,(132799999/5000000),(265600001/10000000),(307918551/50000000)⟩)) (.split (.leaf ⟨⟨37300000000000000000,5,2737,(-13/4)⟩,(8915/65536),⟨9007199254740992,2732,0,0,0,(141353384562439/10000000000000)⟩,0,371197461795,(133199999/5000000),(266400001/10000000),(309032359/50000000)⟩) (.leaf ⟨⟨43200000000000000000,5,2804,(-13/4)⟩,(557/4096),⟨9007199254740992,2804,0,0,0,(28372381042449/2000000000000)⟩,0,406154716873,(133649999/5000000),(267300001/10000000),(309766539/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K16End19D2

namespace ClosedCusp.Dyadic244PriceJ4K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(21/100),(169/800),(1208187613309/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨33000000000000000000,5,2608,(-3)⟩,(563/4096),⟨4503599627370496,2594,0,0,0,(1402438820793663/100000000000000)⟩,0,371197461795,(133199999/5000000),(266400001/10000000),(611116829/100000000)⟩) (.leaf ⟨⟨38200000000000000000,5,2672,(-3)⟩,(4505/32768),⟨4503599627370496,2672,0,0,0,(1407208902982259/100000000000000)⟩,0,402113409916,(133599999/5000000),(267200001/10000000),(76666131/12500000)⟩)) (.split (.leaf ⟨⟨44200000000000000000,5,2737,(-3)⟩,(1127/8192),⟨4503599627370496,2732,0,0,0,(1413448255537467/100000000000000)⟩,0,435604256701,(133999999/5000000),(268000001/10000000),(615541323/100000000)⟩) (.leaf ⟨⟨51200000000000000000,5,2804,(-3)⟩,(9011/65536),⟨9007199254740992,2804,0,0,0,(28372381042449/2000000000000)⟩,0,476626975555,(134449999/5000000),(268900001/10000000),(616998573/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K20End23D2

namespace ClosedCusp.Dyadic244PriceJ4K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(169/800),(17/80),(600766489787/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨30500000000000000000,5,2608,(-3)⟩,(8755/65536),⟨4503599627370496,2594,0,0,0,(1402438820793663/100000000000000)⟩,0,435604256701,(133999999/5000000),(268000001/10000000),(37169103/6250000)⟩) (.leaf ⟨⟨35300000000000000000,5,2672,(-3)⟩,(137/1024),⟨4503599627370496,2672,0,0,0,(1407208902982259/100000000000000)⟩,0,471884457909,(134399999/5000000),(268800001/10000000),(119379773/20000000)⟩)) (.split (.leaf ⟨⟨40900000000000000000,5,2737,(-3)⟩,(137/1024),⟨4503599627370496,2732,0,0,0,(1413448255537467/100000000000000)⟩,0,511186330689,(134799999/5000000),(269600001/10000000),(599092161/100000000)⟩) (.leaf ⟨⟨47300000000000000000,5,2804,(-3)⟩,(137/1024),⟨4503599627370496,2804,0,0,0,(709264800765397/50000000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(600544079/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K24End27D2

namespace ClosedCusp.Dyadic244PriceJ4K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/80),(171/800),(477999041539/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨28200000000000000000,5,2608,(-3)⟩,(133/1024),⟨4503599627370496,2594,0,0,0,(1402438820793663/100000000000000)⟩,0,511186330689,(134799999/5000000),(269600001/10000000),(578574807/100000000)⟩) (.leaf ⟨⟨32600000000000000000,5,2672,(-3)⟩,(4257/32768),⟨4503599627370496,2672,0,0,0,(1407208902982259/100000000000000)⟩,0,553761541208,(135199999/5000000),(270400001/10000000),(580748603/100000000)⟩)) (.split (.leaf ⟨⟨37700000000000000000,5,2737,(-3)⟩,(533/4096),⟨4503599627370496,2732,0,0,0,(1413448255537467/100000000000000)⟩,0,599882716166,(135599999/5000000),(271200001/10000000),(291461253/50000000)⟩) (.leaf ⟨⟨43600000000000000000,5,2804,(-3)⟩,(4259/32768),⟨4503599627370496,2804,0,0,0,(709264800765397/50000000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(1168737/200000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K28End31D2

namespace ClosedCusp.Dyadic244PriceJ4K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171/800),(43/200),(118862831647/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨33400000000000000000,5,2608,(-11/4)⟩,(539/4096),⟨2251799813685248,2594,0,0,0,(1402341697160693/100000000000000)⟩,0,599882716166,(135599999/5000000),(271200001/10000000),(72034523/12500000)⟩) (.leaf ⟨⟨38700000000000000000,5,2672,(-11/4)⟩,(8629/65536),⟨4503599627370496,2672,0,0,0,(1407208902982259/100000000000000)⟩,0,649845188545,(135999999/5000000),(272000001/10000000),(115686951/20000000)⟩)) (.split (.leaf ⟨⟨34800000000000000000,5,2737,(-3)⟩,(4139/32768),⟨4503599627370496,2732,0,0,0,(1413448255537467/100000000000000)⟩,0,703968888741,(136399999/5000000),(272800001/10000000),(283514577/50000000)⟩) (.leaf ⟨⟨51700000000000000000,5,2804,(-11/4)⟩,(8631/65536),⟨4503599627370496,2804,0,0,0,(709264800765397/50000000000000)⟩,0,770264654589,(136849999/5000000),(273700001/10000000),(291014083/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K32End35D2

namespace ClosedCusp.Dyadic244PriceJ4K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/200),(173/800),(2364857068839/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨39600000000000000000,5,2608,(-5/2)⟩,(547/4096),⟨2251799813685248,2594,0,0,0,(1402341697160693/100000000000000)⟩,0,696964281263,(136349999/5000000),(272700001/10000000),(114944277/20000000)⟩) (.leaf ⟨⟨35700000000000000000,5,2672,(-11/4)⟩,(2097/16384),⟨2251799813685248,2672,0,0,0,(281421525935277/20000000000000)⟩,0,762600393219,(136799999/5000000),(273600001/10000000),(112528393/20000000)⟩)) (.split (.leaf ⟨⟨41300000000000000000,5,2737,(-11/4)⟩,(525/4096),⟨4503599627370496,2732,0,0,0,(1413448255537467/100000000000000)⟩,0,826115143778,(137199999/5000000),(274400001/10000000),(112956179/20000000)⟩) (.leaf ⟨⟨47800000000000000000,5,2804,(-11/4)⟩,(525/4096),⟨4503599627370496,2804,0,0,0,(709264800765397/50000000000000)⟩,0,903913945702,(137649999/5000000),(275300001/10000000),(56620907/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K36End39D2

namespace ClosedCusp.Dyadic244PriceJ4K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(173/800),(87/400),(1176169483811/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨36600000000000000000,5,2608,(-5/2)⟩,(133/1024),⟨2251799813685248,2594,0,0,0,(1402341697160693/100000000000000)⟩,0,817895160755,(137149999/5000000),(274300001/10000000),(111803003/20000000)⟩) (.leaf ⟨⟨42300000000000000000,5,2672,(-5/2)⟩,(133/1024),⟨2251799813685248,2672,0,0,0,(281421525935277/20000000000000)⟩,0,894919851665,(137599999/5000000),(275200001/10000000),(140107993/25000000)⟩)) (.split (.leaf ⟨⟨49000000000000000000,5,2737,(-5/2)⟩,(133/1024),⟨2251799813685248,2732,0,0,0,(176667675079023/12500000000000)⟩,0,969455101915,(137999999/5000000),(276000001/10000000),(70319473/12500000)⟩) (.leaf ⟨⟨56600000000000000000,5,2804,(-5/2)⟩,(133/1024),⟨4503599627370496,2804,0,0,0,(709264800765397/50000000000000)⟩,0,1060752841722,(138449999/5000000),(276900001/10000000),(563972653/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K40End43D2

namespace ClosedCusp.Dyadic244PriceJ4K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/400),(7/32),(234006252367/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨43400000000000000000,5,2608,(-9/4)⟩,(135/1024),⟨2251799813685248,2594,0,0,0,(1402341697160693/100000000000000)⟩,0,959808862478,(137949999/5000000),(275900001/10000000),(556839039/100000000)⟩) (.leaf ⟨⟨64500000000000000000,5,2672,(-2)⟩,(561/4096),⟨2251799813685248,2672,0,0,0,(281421525935277/20000000000000)⟩,0,1050198174596,(138399999/5000000),(276800001/10000000),(571635823/100000000)⟩)) (.split (.leaf ⟨⟨58100000000000000000,5,2737,(-9/4)⟩,(135/1024),⟨2251799813685248,2732,0,0,0,(176667675079023/12500000000000)⟩,0,1137666101035,(138799999/5000000),(277600001/10000000),(112070693/20000000)⟩) (.leaf ⟨⟨67100000000000000000,5,2804,(-9/4)⟩,(135/1024),⟨2251799813685248,2804,0,0,0,(1418418071186177/100000000000000)⟩,0,1244804991196,(139249999/5000000),(278500001/10000000),(561759043/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K44End47D2

namespace ClosedCusp.Dyadic244PriceJ4K48End51D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(11/50),(232768368801/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨51500000000000000000,5,2608,(-2)⟩,(547/4096),⟨1125899906842624,2594,0,0,0,(1402220386601963/100000000000000)⟩,0,1126346134192,(138749999/5000000),(277500001/10000000),(277342711/50000000)⟩) (.leaf ⟨⟨59600000000000000000,5,2672,(-2)⟩,(8737/65536),⟨1125899906842624,2672,0,0,0,(140698129579083/10000000000000)⟩,0,1232418974584,(139199999/5000000),(278400001/10000000),(27803991/5000000)⟩)) (.split (.leaf ⟨⟨53600000000000000000,5,2737,(-9/4)⟩,(525/4096),⟨2251799813685248,2732,0,0,0,(176667675079023/12500000000000)⟩,0,1335063537124,(139599999/5000000),(279200001/10000000),(272483497/50000000)⟩) (.leaf ⟨⟨79600000000000000000,5,2804,(-2)⟩,(273/2048),⟨2251799813685248,2804,0,0,0,(1418418071186177/100000000000000)⟩,0,1460792189434,(140049999/5000000),(280100001/10000000),(559567891/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K48End51D2

namespace ClosedCusp.Dyadic244PriceJ4K52End55D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(177/800),(578988765003/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨61100000000000000000,5,2608,(-7/4)⟩,(277/2048),⟨1125899906842624,2594,0,0,0,(1402220386601963/100000000000000)⟩,0,1321779432974,(139549999/5000000),(279100001/10000000),(27627691/5000000)⟩) (.leaf ⟨⟨55000000000000000000,5,2672,(-2)⟩,(533/4096),⟨1125899906842624,2672,0,0,0,(140698129579083/10000000000000)⟩,0,1431866566060,(139949999/5000000),(279900001/10000000),(135369063/25000000)⟩)) (.split (.leaf ⟨⟨81600000000000000000,6,2737,(-7/4)⟩,(277/2048),⟨1125899906842624,2732,0,0,0,(282641663692587/20000000000000)⟩,0,1566711574280,(140399999/5000000),(280800001/10000000),(2780079/500000)⟩) (.leaf ⟨⟨94300000000000000000,6,2804,(-7/4)⟩,(277/2048),⟨1125899906842624,2804,0,0,0,(1418279343351371/100000000000000)⟩,0,1714255514561,(140849999/5000000),(281700001/10000000),(557398853/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K52End55D2

namespace ClosedCusp.Dyadic244PriceJ4K56End59D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(460822510657/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨72500000000000000000,5,2608,(-3/2)⟩,(281/2048),⟨1125899906842624,2594,0,0,0,(1402220386601963/100000000000000)⟩,0,1551122533649,(140349999/5000000),(280700001/10000000),(110088779/20000000)⟩) (.leaf ⟨⟨65200000000000000000,5,2672,(-7/4)⟩,(541/4096),⟨1125899906842624,2672,0,0,0,(140698129579083/10000000000000)⟩,0,1680310981081,(140749999/5000000),(281500001/10000000),(67425631/12500000)⟩)) (.split (.leaf ⟨⟨75400000000000000000,5,2737,(-7/4)⟩,(541/4096),⟨1125899906842624,2732,0,0,0,(282641663692587/20000000000000)⟩,0,1838553064126,(141199999/5000000),(282400001/10000000),(540780767/100000000)⟩) (.leaf ⟨⟨87000000000000000000,6,2804,(-7/4)⟩,(135/1024),⟨1125899906842624,2804,0,0,0,(1418279343351371/100000000000000)⟩,0,2011697481995,(141649999/5000000),(283300001/10000000),(271078277/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K56End59D2

namespace ClosedCusp.Dyadic244PriceJ4K60End61D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(2289311465687/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨70400000000000000000,5,2608,(-3/2)⟩,(547/4096),⟨562949953421312,2594,0,0,0,(350517309351339/25000000000000)⟩,0,1820259155477,(141149999/5000000),(282300001/10000000),(535310431/100000000)⟩) (.leaf ⟨⟨81300000000000000000,5,2672,(-3/2)⟩,(547/4096),⟨1125899906842624,2672,0,0,0,(140698129579083/10000000000000)⟩,0,1971863202946,(141549999/5000000),(283100001/10000000),(268677371/50000000)⟩)) (.split (.leaf ⟨⟨93900000000000000000,6,2737,(-3/2)⟩,(547/4096),⟨1125899906842624,2732,0,0,0,(282641663692587/20000000000000)⟩,0,2157562007648,(141999999/5000000),(284000001/10000000),(538719197/100000000)⟩) (.leaf ⟨⟨84400000000000000000,6,2804,(-7/4)⟩,(8403/65536),⟨1125899906842624,2804,0,0,0,(1418279343351371/100000000000000)⟩,0,2360748864268,(142449999/5000000),(284900001/10000000),(65896789/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ4K60End61D2

namespace ClosedCusp.Dyadic244PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(2287426328809/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨83800000000000000000,6,2608,(-5/4)⟩,(563/4096),⟨562949953421312,2594,0,0,0,(350517309351339/25000000000000)⟩,0,1932817695470,(141449999/5000000),(282900001/10000000),(271332191/50000000)⟩) (.leaf ⟨⟨75300000000000000000,5,2672,(-3/2)⟩,(271/2048),⟨1125899906842624,2672,0,0,0,(140698129579083/10000000000000)⟩,0,2093796413676,(141849999/5000000),(283700001/10000000),(531726203/100000000)⟩)) (.split (.leaf ⟨⟨87000000000000000000,6,2737,(-3/2)⟩,(271/2048),⟨1125899906842624,2732,0,0,0,(282641663692587/20000000000000)⟩,0,2290978191158,(142299999/5000000),(284600001/10000000),(533087769/100000000)⟩) (.leaf ⟨⟨78200000000000000000,5,2804,(-7/4)⟩,(65/512),⟨1125899906842624,2804,0,0,0,(1418279343351371/100000000000000)⟩,0,2506729421295,(142749999/5000000),(285500001/10000000),(521609493/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K0End3D2

namespace ClosedCusp.Dyadic244PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(569220396921/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨77400000000000000000,5,2608,(-5/4)⟩,(551/4096),⟨562949953421312,2594,0,0,0,(350517309351339/25000000000000)⟩,0,2245613783548,(142199999/5000000),(284400001/10000000),(4129351/781250)⟩) (.leaf ⟨⟨89400000000000000000,6,2672,(-5/4)⟩,(551/4096),⟨562949953421312,2672,0,0,0,(703412041127131/50000000000000)⟩,0,2432644370710,(142599999/5000000),(285200001/10000000),(33161247/6250000)⟩)) (.split (.leaf ⟨⟨103000000000000000000,6,2737,(-5/4)⟩,(551/4096),⟨562949953421312,2732,0,0,0,(1413042967811073/100000000000000)⟩,0,2661736911831,(143049999/5000000),(286100001/10000000),(132982637/25000000)⟩) (.leaf ⟨⟨119000000000000000000,6,2804,(-5/4)⟩,(275/2048),⟨1125899906842624,2804,0,0,0,(1418279343351371/100000000000000)⟩,0,2912404078915,(143499999/5000000),(287000001/10000000),(1333203/250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K4End7D2

namespace ClosedCusp.Dyadic244PriceJ5K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(17/75),(2265785709997/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨71500000000000000000,5,2608,(-5/4)⟩,(269/2048),⟨562949953421312,2594,0,0,0,(350517309351339/25000000000000)⟩,0,2635252187043,(142999999/5000000),(286000001/10000000),(12845899/2500000)⟩) (.leaf ⟨⟨82500000000000000000,6,2672,(-5/4)⟩,(269/2048),⟨562949953421312,2672,0,0,0,(703412041127131/50000000000000)⟩,0,2854734614285,(143399999/5000000),(286800001/10000000),(103167757/20000000)⟩)) (.split (.leaf ⟨⟨95200000000000000000,6,2737,(-5/4)⟩,(269/2048),⟨562949953421312,2732,0,0,0,(1413042967811073/100000000000000)⟩,0,3123577201754,(143849999/5000000),(287700001/10000000),(517181459/100000000)⟩) (.leaf ⟨⟨109000000000000000000,6,2804,(-5/4)⟩,(537/4096),⟨562949953421312,2804,0,0,0,(1418107193217241/100000000000000)⟩,0,3417737847327,(144299999/5000000),(288600001/10000000),(518524167/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K8End11D2

namespace ClosedCusp.Dyadic244PriceJ5K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/75),(547/2400),(1127195954057/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨84800000000000000000,6,2608,(-1)⟩,(545/4096),⟨562949953421312,2594,0,0,0,(350517309351339/25000000000000)⟩,0,3061726229131,(143749999/5000000),(287500001/10000000),(128147793/25000000)⟩) (.leaf ⟨⟨97900000000000000000,6,2672,(-1)⟩,(545/4096),⟨562949953421312,2672,0,0,0,(703412041127131/50000000000000)⟩,0,3350062103661,(144199999/5000000),(288400001/10000000),(256961287/50000000)⟩)) (.split (.leaf ⟨⟨112000000000000000000,6,2737,(-1)⟩,(545/4096),⟨562949953421312,2732,0,0,0,(1413042967811073/100000000000000)⟩,0,3665551802641,(144649999/5000000),(289300001/10000000),(515254009/100000000)⟩) (.leaf ⟨⟨130000000000000000000,6,2804,(-1)⟩,(17/128),⟨562949953421312,2804,0,0,0,(1418107193217241/100000000000000)⟩,0,4010752518039,(145099999/5000000),(290200001/10000000),(516585477/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K12End15D2

namespace ClosedCusp.Dyadic244PriceJ5K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(547/2400),(11/48),(1121636955429/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨100000000000000000000,6,2608,(-3/4)⟩,(69/512),⟨281474976710656,2594,0,0,0,(700940679160021/50000000000000)⟩,0,3592969013886,(144549999/5000000),(289100001/10000000),(63838141/12500000)⟩) (.leaf ⟨⟨90400000000000000000,6,2672,(-1)⟩,(531/4096),⟨562949953421312,2672,0,0,0,(703412041127131/50000000000000)⟩,0,3931334297144,(144999999/5000000),(290000001/10000000),(499503999/100000000)⟩)) (.split (.leaf ⟨⟨104000000000000000000,6,2737,(-1)⟩,(531/4096),⟨562949953421312,2732,0,0,0,(1413042967811073/100000000000000)⟩,0,4301564888583,(145449999/5000000),(290900001/10000000),(10016541/2000000)⟩) (.leaf ⟨⟨154000000000000000000,6,2804,(-3/4)⟩,(551/4096),⟨562949953421312,2804,0,0,0,(1418107193217241/100000000000000)⟩,0,4706661680777,(145899999/5000000),(291800001/10000000),(514665801/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K16End19D2

namespace ClosedCusp.Dyadic244PriceJ5K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/48),(553/2400),(2232754689121/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨92900000000000000000,6,2608,(-3/4)⟩,(135/1024),⟨281474976710656,2594,0,0,0,(700940679160021/50000000000000)⟩,0,4216388196932,(145349999/5000000),(290700001/10000000),(24818147/5000000)⟩) (.leaf ⟨⟨107000000000000000000,6,2672,(-3/4)⟩,(135/1024),⟨281474976710656,2672,0,0,0,(87914306184809/6250000000000)⟩,0,4613463535201,(145799999/5000000),(291600001/10000000),(12441869/2500000)⟩)) (.split (.leaf ⟨⟨123000000000000000000,6,2737,(-3/4)⟩,(539/4096),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,5047933159029,(146249999/5000000),(292500001/10000000),(99797319/20000000)⟩) (.leaf ⟨⟨111000000000000000000,6,2804,(-1)⟩,(259/2048),⟨562949953421312,2804,0,0,0,(1418107193217241/100000000000000)⟩,0,5523318648472,(146699999/5000000),(293400001/10000000),(243981697/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K20End23D2

namespace ClosedCusp.Dyadic244PriceJ5K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(553/2400),(139/600),(2222474721173/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨85800000000000000000,6,2608,(-3/4)⟩,(33/256),⟨281474976710656,2594,0,0,0,(700940679160021/50000000000000)⟩,0,4947977385421,(146149999/5000000),(292300001/10000000),(241134501/50000000)⟩) (.leaf ⟨⟨99000000000000000000,6,2672,(-3/4)⟩,(33/256),⟨281474976710656,2672,0,0,0,(87914306184809/6250000000000)⟩,0,5413949611483,(146599999/5000000),(293200001/10000000),(483572023/100000000)⟩)) (.split (.leaf ⟨⟨114000000000000000000,6,2737,(-3/4)⟩,(527/4096),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,5923804438160,(147049999/5000000),(294100001/10000000),(242437521/50000000)⟩) (.leaf ⟨⟨131000000000000000000,6,2804,(-3/4)⟩,(527/4096),⟨562949953421312,2804,0,0,0,(1418107193217241/100000000000000)⟩,0,6481674477934,(147499999/5000000),(295000001/10000000),(24308903/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K24End27D2

namespace ClosedCusp.Dyadic244PriceJ5K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(559/2400),(2211887540623/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨79300000000000000000,5,2608,(-3/4)⟩,(257/2048),⟨281474976710656,2594,0,0,0,(700940679160021/50000000000000)⟩,0,5806505251213,(146949999/5000000),(293900001/10000000),(93684161/20000000)⟩) (.leaf ⟨⟨91400000000000000000,6,2672,(-3/4)⟩,(257/2048),⟨281474976710656,2672,0,0,0,(87914306184809/6250000000000)⟩,0,6353328724077,(147399999/5000000),(294800001/10000000),(469714611/100000000)⟩)) (.split (.leaf ⟨⟨105000000000000000000,6,2737,(-3/4)⟩,(513/4096),⟨281474976710656,2732,0,0,0,(706418997101749/50000000000000)⟩,0,6951648905811,(147849999/5000000),(295700001/10000000),(117752101/25000000)⟩) (.leaf ⟨⟨121000000000000000000,6,2804,(-3/4)⟩,(513/4096),⟨281474976710656,2804,0,0,0,(1417894047315399/100000000000000)⟩,0,7606315462086,(148299999/5000000),(296600001/10000000),(236151091/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle244.bank) cert ActualS8Row244.row 247 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row244.row ActualS8Row244.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle244.bank) (BucketOracle.proves DyadicOracle244.sound pe) pe cert _ _ _ 247 rfl rfl (S8RowBasis.geometry 42).1 (S8RowBasis.geometry 42).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic244PriceJ5K28End31D2
