import S8.RealRows.ActualS8Row247
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle247

namespace ClosedCusp.Dyadic247PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(2484465505389/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨53700000000000000000,5,2873,(-7/2)⟩,(2401/16384),⟨18014398509481984,2862,0,0,0,(284435940700381/20000000000000)⟩,0,236685951451,(130949999/5000000),(261900001/10000000),(673786179/100000000)⟩) (.leaf ⟨⟨62300000000000000000,5,2943,(-7/2)⟩,(9617/65536),⟨18014398509481984,2940,0,0,0,(1426089073243499/100000000000000)⟩,0,253847619319,(131299999/5000000),(262600001/10000000),(169221473/25000000)⟩)) (.split (.leaf ⟨⟨72200000000000000000,5,3015,(-7/2)⟩,(2405/16384),⟨18014398509481984,3012,0,0,0,(178739462513477/12500000000000)⟩,0,274989843169,(263399999/10000000),(263400001/10000000),(679180973/100000000)⟩) (.leaf ⟨⟨83700000000000000000,6,3089,(-7/2)⟩,(4811/32768),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,297892940846,(132099999/5000000),(264200001/10000000),(681476067/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K0End3D2

namespace ClosedCusp.Dyadic247PriceJ4K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(41/200),(33/160),(2471795276943/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨63700000000000000000,5,2873,(-13/4)⟩,(605/4096),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,272253648512,(131649999/5000000),(263300001/10000000),(336577999/50000000)⟩) (.leaf ⟨⟨73800000000000000000,5,2943,(-13/4)⟩,(2421/16384),⟨18014398509481984,2940,0,0,0,(1426089073243499/100000000000000)⟩,0,294928856560,(132049999/5000000),(264100001/10000000),(675437767/100000000)⟩)) (.split (.leaf ⟨⟨85500000000000000000,6,3015,(-13/4)⟩,(9689/65536),⟨18014398509481984,3012,0,0,0,(178739462513477/12500000000000)⟩,0,319492616196,(132449999/5000000),(264900001/10000000),(338859767/50000000)⟩) (.leaf ⟨⟨77200000000000000000,5,3089,(-7/2)⟩,(9405/65536),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,346102219343,(132849999/5000000),(265700001/10000000),(332665319/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K4End7D2

namespace ClosedCusp.Dyadic247PriceJ4K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33/160),(83/400),(12284924711/5000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨58800000000000000000,5,2873,(-13/4)⟩,(589/4096),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,319492616196,(132449999/5000000),(264900001/10000000),(131146909/20000000)⟩) (.leaf ⟨⟨68100000000000000000,5,2943,(-13/4)⟩,(9425/65536),⟨18014398509481984,2940,0,0,0,(1426089073243499/100000000000000)⟩,0,346102219343,(132849999/5000000),(265700001/10000000),(657998691/100000000)⟩)) (.split (.leaf ⟨⟨78900000000000000000,5,3015,(-13/4)⟩,(9431/65536),⟨18014398509481984,3012,0,0,0,(178739462513477/12500000000000)⟩,0,374928058307,(133249999/5000000),(266500001/10000000),(660262851/100000000)⟩) (.leaf ⟨⟨91400000000000000000,6,3089,(-13/4)⟩,(2359/16384),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,406154716873,(133649999/5000000),(267300001/10000000),(41407939/6250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K8End11D2

namespace ClosedCusp.Dyadic247PriceJ4K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(1221447423437/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨54200000000000000000,5,2873,(-13/4)⟩,(573/4096),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,374928058307,(133249999/5000000),(266500001/10000000),(638603889/100000000)⟩) (.leaf ⟨⟨62800000000000000000,5,2943,(-13/4)⟩,(4585/32768),⟨9007199254740992,2940,0,0,0,(1426012722453947/100000000000000)⟩,0,406154716873,(133649999/5000000),(267300001/10000000),(12816999/2000000)⟩)) (.split (.leaf ⟨⟨72700000000000000000,5,3015,(-13/4)⟩,(9175/65536),⟨18014398509481984,3012,0,0,0,(178739462513477/12500000000000)⟩,0,439982152264,(134049999/5000000),(268100001/10000000),(643096043/100000000)⟩) (.leaf ⟨⟨84300000000000000000,6,3089,(-13/4)⟩,(287/2048),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,476626975555,(134449999/5000000),(268900001/10000000),(645342167/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K12End15D2

namespace ClosedCusp.Dyadic247PriceJ4K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(21/100),(1214585800503/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨50000000000000000000,5,2873,(-13/4)⟩,(557/4096),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,439982152264,(134049999/5000000),(268100001/10000000),(124352111/20000000)⟩) (.leaf ⟨⟨57900000000000000000,5,2943,(-13/4)⟩,(8917/65536),⟨9007199254740992,2940,0,0,0,(1426012722453947/100000000000000)⟩,0,476626975555,(134449999/5000000),(268900001/10000000),(311994043/50000000)⟩)) (.split (.leaf ⟨⟨67100000000000000000,5,3015,(-13/4)⟩,(279/2048),⟨9007199254740992,3012,0,0,0,(357459201450839/25000000000000)⟩,0,516323838724,(134849999/5000000),(269700001/10000000),(626215669/100000000)⟩) (.leaf ⟨⟨77700000000000000000,5,3089,(-13/4)⟩,(8929/65536),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(628443303/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K16End19D2

namespace ClosedCusp.Dyadic247PriceJ4K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(21/100),(169/800),(1208101829631/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨59300000000000000000,5,2873,(-3)⟩,(9017/65536),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,516323838724,(134849999/5000000),(269700001/10000000),(619210713/100000000)⟩) (.leaf ⟨⟨53500000000000000000,5,2943,(-13/4)⟩,(4345/32768),⟨9007199254740992,2940,0,0,0,(1426012722453947/100000000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(607409727/100000000)⟩)) (.split (.leaf ⟨⟨61900000000000000000,5,3015,(-13/4)⟩,(4347/32768),⟨9007199254740992,3012,0,0,0,(357459201450839/25000000000000)⟩,0,605911637695,(135649999/5000000),(271300001/10000000),(609618373/100000000)⟩) (.leaf ⟨⟨71600000000000000000,5,3089,(-13/4)⟩,(17/128),⟨18014398509481984,3084,0,0,0,(1434129191489623/100000000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(611827093/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K20End23D2

namespace ClosedCusp.Dyadic247PriceJ4K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(169/800),(17/80),(2402725815401/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨54700000000000000000,5,2873,(-3)⟩,(8769/65536),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,605911637695,(135649999/5000000),(271300001/10000000),(602737259/100000000)⟩) (.leaf ⟨⟨63300000000000000000,5,2943,(-3)⟩,(8775/65536),⟨9007199254740992,2940,0,0,0,(1426012722453947/100000000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(604930517/100000000)⟩)) (.split (.leaf ⟨⟨73300000000000000000,5,3015,(-3)⟩,(549/4096),⟨9007199254740992,3012,0,0,0,(357459201450839/25000000000000)⟩,0,711043893695,(136449999/5000000),(272900001/10000000),(607123853/100000000)⟩) (.leaf ⟨⟨84900000000000000000,6,3089,(-3)⟩,(549/4096),⟨9007199254740992,3084,0,0,0,(1434047438127271/100000000000000)⟩,0,778005943067,(136899999/5000000),(273800001/10000000),(608575377/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K24End27D2

namespace ClosedCusp.Dyadic247PriceJ4K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/80),(171/800),(597477324669/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨50500000000000000000,5,2873,(-3)⟩,(533/4096),⟨9007199254740992,2862,0,0,0,(44440809357307/3125000000000)⟩,0,711043893695,(136449999/5000000),(272900001/10000000),(586542311/100000000)⟩) (.leaf ⟨⟨58400000000000000000,5,2943,(-3)⟩,(8531/65536),⟨9007199254740992,2940,0,0,0,(1426012722453947/100000000000000)⟩,0,770264654589,(136849999/5000000),(273700001/10000000),(588716227/100000000)⟩)) (.split (.leaf ⟨⟨67600000000000000000,5,3015,(-3)⟩,(267/2048),⟨9007199254740992,3012,0,0,0,(357459201450839/25000000000000)⟩,0,834417739004,(137249999/5000000),(274500001/10000000),(590890247/100000000)⟩) (.leaf ⟨⟨78200000000000000000,5,3089,(-3)⟩,(267/2048),⟨9007199254740992,3084,0,0,0,(1434047438127271/100000000000000)⟩,0,912998431886,(137699999/5000000),(275400001/10000000),(592335801/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K28End31D2

namespace ClosedCusp.Dyadic247PriceJ4K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171/800),(43/200),(2376881913101/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨59900000000000000000,5,2873,(-11/4)⟩,(135/1024),⟨4503599627370496,2862,0,0,0,(711006871554683/50000000000000)⟩,0,834417739004,(137249999/5000000),(274500001/10000000),(146046689/25000000)⟩) (.leaf ⟨⟨69200000000000000000,5,2943,(-11/4)⟩,(8643/65536),⟨4503599627370496,2940,0,0,0,(1425917477467371/100000000000000)⟩,0,903913945702,(137649999/5000000),(275300001/10000000),(293172727/50000000)⟩)) (.split (.leaf ⟨⟨80100000000000000000,6,3015,(-11/4)⟩,(135/1024),⟨9007199254740992,3012,0,0,0,(357459201450839/25000000000000)⟩,0,989039394069,(138099999/5000000),(276200001/10000000),(29388997/5000000)⟩) (.leaf ⟨⟨72200000000000000000,5,3089,(-3)⟩,(8293/65536),⟨9007199254740992,3084,0,0,0,(1434047438127271/100000000000000)⟩,0,1071413585016,(138499999/5000000),(277000001/10000000),(288185111/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K32End35D2

namespace ClosedCusp.Dyadic247PriceJ4K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/200),(173/800),(1182216653891/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨70900000000000000000,5,2873,(-5/2)⟩,(547/4096),⟨4503599627370496,2862,0,0,0,(711006871554683/50000000000000)⟩,0,979198287670,(138049999/5000000),(276100001/10000000),(581855351/100000000)⟩) (.leaf ⟨⟨63900000000000000000,5,2943,(-11/4)⟩,(2101/16384),⟨4503599627370496,2940,0,0,0,(1425917477467371/100000000000000)⟩,0,1060752841722,(138449999/5000000),(276900001/10000000),(11409739/2000000)⟩)) (.split (.leaf ⟨⟨73900000000000000000,5,3015,(-11/4)⟩,(8401/65536),⟨4503599627370496,3012,0,0,0,(714869239435429/50000000000000)⟩,0,1160648480779,(138899999/5000000),(277800001/10000000),(571914847/100000000)⟩) (.leaf ⟨⟨109000000000000000000,6,3089,(-5/2)⟩,(8755/65536),⟨4503599627370496,3084,0,0,0,(286789130033367/20000000000000)⟩,0,1257315489345,(139299999/5000000),(278600001/10000000),(29378279/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K36End39D2

namespace ClosedCusp.Dyadic247PriceJ4K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(173/800),(87/400),(588024179253/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨84100000000000000000,6,2873,(-9/4)⟩,(277/2048),⟨2251799813685248,2862,0,0,0,(710949469568661/50000000000000)⟩,0,1149099835437,(138849999/5000000),(277700001/10000000),(579547721/100000000)⟩) (.leaf ⟨⟨75700000000000000000,5,2943,(-5/2)⟩,(533/4096),⟨4503599627370496,2940,0,0,0,(1425917477467371/100000000000000)⟩,0,1244804991196,(139249999/5000000),(278500001/10000000),(568220307/100000000)⟩)) (.split (.leaf ⟨⟨112000000000000000000,6,3015,(-9/4)⟩,(277/2048),⟨4503599627370496,3012,0,0,0,(714869239435429/50000000000000)⟩,0,1362033609595,(139699999/5000000),(279400001/10000000),(291544079/50000000)⟩) (.leaf ⟨⟨101000000000000000000,6,3089,(-5/2)⟩,(533/4096),⟨4503599627370496,3084,0,0,0,(286789130033367/20000000000000)⟩,0,1475473395013,(140099999/5000000),(280200001/10000000),(28588037/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K40End43D2

namespace ClosedCusp.Dyadic247PriceJ4K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/400),(7/32),(2339580347881/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨77600000000000000000,5,2873,(-9/4)⟩,(135/1024),⟨2251799813685248,2862,0,0,0,(710949469568661/50000000000000)⟩,0,1348481148740,(139649999/5000000),(279300001/10000000),(2255471/400000)⟩) (.leaf ⟨⟨89700000000000000000,6,2943,(-9/4)⟩,(135/1024),⟨4503599627370496,2940,0,0,0,(1425917477467371/100000000000000)⟩,0,1475473395013,(140099999/5000000),(280200001/10000000),(14131831/2500000)⟩)) (.split (.leaf ⟨⟨103000000000000000000,6,3015,(-9/4)⟩,(135/1024),⟨4503599627370496,3012,0,0,0,(714869239435429/50000000000000)⟩,0,1598361247516,(140499999/5000000),(281000001/10000000),(567381897/100000000)⟩) (.leaf ⟨⟨93300000000000000000,6,3089,(-5/2)⟩,(259/2048),⟨4503599627370496,3084,0,0,0,(286789130033367/20000000000000)⟩,0,1748885773103,(140949999/5000000),(281900001/10000000),(277764277/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K44End47D2

namespace ClosedCusp.Dyadic247PriceJ4K48End51D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(11/50),(232748548521/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨71600000000000000000,5,2873,(-9/4)⟩,(525/4096),⟨2251799813685248,2862,0,0,0,(710949469568661/50000000000000)⟩,0,1582457287374,(140449999/5000000),(280900001/10000000),(137113527/25000000)⟩) (.leaf ⟨⟨106000000000000000000,6,2943,(-2)⟩,(273/2048),⟨2251799813685248,2940,0,0,0,(1425798939716301/100000000000000)⟩,0,1731484068907,(140899999/5000000),(281800001/10000000),(22522233/4000000)⟩)) (.split (.leaf ⟨⟨95600000000000000000,6,3015,(-9/4)⟩,(525/4096),⟨4503599627370496,3012,0,0,0,(714869239435429/50000000000000)⟩,0,1875694299732,(141299999/5000000),(282600001/10000000),(110388219/20000000)⟩) (.leaf ⟨⟨141000000000000000000,6,3089,(-2)⟩,(273/2048),⟨4503599627370496,3084,0,0,0,(286789130033367/20000000000000)⟩,0,2052336466859,(141749999/5000000),(283500001/10000000),(70817953/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K48End51D2

namespace ClosedCusp.Dyadic247PriceJ4K52End55D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(177/800),(231542205527/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨109000000000000000000,6,2873,(-7/4)⟩,(277/2048),⟨2251799813685248,2862,0,0,0,(710949469568661/50000000000000)⟩,0,1857030829614,(141249999/5000000),(282500001/10000000),(559477643/100000000)⟩) (.leaf ⟨⟨125000000000000000000,6,2943,(-7/4)⟩,(277/2048),⟨2251799813685248,2940,0,0,0,(1425798939716301/100000000000000)⟩,0,2031915377811,(141699999/5000000),(283400001/10000000),(280430303/50000000)⟩)) (.split (.leaf ⟨⟨145000000000000000000,6,3015,(-7/4)⟩,(277/2048),⟨2251799813685248,3012,0,0,0,(1429616218670851/100000000000000)⟩,0,2201147651393,(142099999/5000000),(284200001/10000000),(70367419/12500000)⟩) (.leaf ⟨⟨130000000000000000000,6,3089,(-2)⟩,(533/4096),⟨2251799813685248,3084,0,0,0,(1433819213313073/100000000000000)⟩,0,2408439154792,(142549999/5000000),(285100001/10000000),(551171729/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K52End55D2

namespace ClosedCusp.Dyadic247PriceJ4K56End59D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(460827123023/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨100000000000000000000,6,2873,(-7/4)⟩,(541/4096),⟨2251799813685248,2862,0,0,0,(710949469568661/50000000000000)⟩,0,2179245866319,(142049999/5000000),(284100001/10000000),(272107741/50000000)⟩) (.leaf ⟨⟨116000000000000000000,6,2943,(-7/4)⟩,(135/1024),⟨2251799813685248,2940,0,0,0,(1425798939716301/100000000000000)⟩,0,2384474784797,(142499999/5000000),(285000001/10000000),(136397789/25000000)⟩)) (.split (.leaf ⟨⟨104000000000000000000,6,3015,(-2)⟩,(519/4096),⟨2251799813685248,3012,0,0,0,(1429616218670851/100000000000000)⟩,0,2583070697568,(142899999/5000000),(285800001/10000000),(267340503/50000000)⟩) (.leaf ⟨⟨155000000000000000000,6,3089,(-7/4)⟩,(135/1024),⟨2251799813685248,3084,0,0,0,(1433819213313073/100000000000000)⟩,0,2826329530271,(143349999/5000000),(286700001/10000000),(274512819/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K56End59D2

namespace ClosedCusp.Dyadic247PriceJ4K60End61D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(2289144546409/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨125000000000000000000,6,2873,(-3/2)⟩,(547/4096),⟨1125899906842624,2862,0,0,0,(710878130994611/50000000000000)⟩,0,2557368714689,(142849999/5000000),(285700001/10000000),(542127843/100000000)⟩) (.leaf ⟨⟨144000000000000000000,6,2943,(-3/2)⟩,(8739/65536),⟨1125899906842624,2940,0,0,0,(1425651761646959/100000000000000)⟩,0,2798207081565,(143299999/5000000),(286600001/10000000),(2173969/400000)⟩)) (.split (.leaf ⟨⟨167000000000000000000,6,3015,(-3/2)⟩,(273/2048),⟨2251799813685248,3012,0,0,0,(1429616218670851/100000000000000)⟩,0,3061726229131,(143749999/5000000),(287500001/10000000),(544856723/100000000)⟩) (.leaf ⟨⟨193000000000000000000,6,3089,(-3/2)⟩,(8737/65536),⟨2251799813685248,3084,0,0,0,(1433819213313073/100000000000000)⟩,0,3316728428779,(144149999/5000000),(288300001/10000000),(273450333/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ4K60End61D2

namespace ClosedCusp.Dyadic247PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(1143640772973/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨116000000000000000000,6,2873,(-3/2)⟩,(271/2048),⟨1125899906842624,2862,0,0,0,(710878130994611/50000000000000)⟩,0,2715507564249,(143149999/5000000),(286300001/10000000),(268242981/50000000)⟩) (.leaf ⟨⟨134000000000000000000,6,2943,(-3/2)⟩,(8657/65536),⟨1125899906842624,2940,0,0,0,(1425651761646959/100000000000000)⟩,0,2971238544008,(143599999/5000000),(287200001/10000000),(107569493/20000000)⟩)) (.split (.leaf ⟨⟨154000000000000000000,6,3015,(-3/2)⟩,(541/4096),⟨2251799813685248,3012,0,0,0,(1429616218670851/100000000000000)⟩,0,3251052805608,(144049999/5000000),(288100001/10000000),(539209023/100000000)⟩) (.leaf ⟨⟨178000000000000000000,6,3089,(-3/2)⟩,(541/4096),⟨2251799813685248,3084,0,0,0,(1433819213313073/100000000000000)⟩,0,3521823460643,(144449999/5000000),(288900001/10000000),(541245429/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K0End3D2

namespace ClosedCusp.Dyadic247PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(17785203653/7812500000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨137000000000000000000,6,2873,(-5/4)⟩,(275/2048),⟨1125899906842624,2862,0,0,0,(710878130994611/50000000000000)⟩,0,3186677646907,(143949999/5000000),(287900001/10000000),(133657977/25000000)⟩) (.leaf ⟨⟨158000000000000000000,6,2943,(-5/4)⟩,(275/2048),⟨1125899906842624,2940,0,0,0,(1425651761646959/100000000000000)⟩,0,3452086683743,(144349999/5000000),(288700001/10000000),(53665459/10000000)⟩)) (.split (.leaf ⟨⟨183000000000000000000,6,3015,(-5/4)⟩,(275/2048),⟨1125899906842624,3012,0,0,0,(357366139236503/25000000000000)⟩,0,3777184474473,(144799999/5000000),(289600001/10000000),(538005179/100000000)⟩) (.leaf ⟨⟨211000000000000000000,6,3089,(-5/4)⟩,(549/4096),⟨1125899906842624,3084,0,0,0,(716831262492829/50000000000000)⟩,0,4132898116779,(145249999/5000000),(290500001/10000000),(33709739/6250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K4End7D2

namespace ClosedCusp.Dyadic247PriceJ5K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(17/75),(2265473661837/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨126000000000000000000,6,2873,(-5/4)⟩,(537/4096),⟨1125899906842624,2862,0,0,0,(710878130994611/50000000000000)⟩,0,3739600860992,(144749999/5000000),(289500001/10000000),(129966727/25000000)⟩) (.leaf ⟨⟨188000000000000000000,6,2943,(-1)⟩,(557/4096),⟨1125899906842624,2940,0,0,0,(1425651761646959/100000000000000)⟩,0,4091775093419,(145199999/5000000),(290400001/10000000),(26697553/5000000)⟩)) (.split (.leaf ⟨⟨169000000000000000000,6,3015,(-5/4)⟩,(537/4096),⟨1125899906842624,3012,0,0,0,(357366139236503/25000000000000)⟩,0,4432567042535,(145599999/5000000),(291200001/10000000),(523212061/100000000)⟩) (.leaf ⟨⟨250000000000000000000,6,3089,(-1)⟩,(557/4096),⟨1125899906842624,3084,0,0,0,(716831262492829/50000000000000)⟩,0,4850000868742,(146049999/5000000),(292100001/10000000),(268649169/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K8End11D2

namespace ClosedCusp.Dyadic247PriceJ5K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/75),(547/2400),(1127093170071/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨150000000000000000000,6,2873,(-1)⟩,(17/128),⟨562949953421312,2862,0,0,0,(17769741994949/1250000000000)⟩,0,4388462263544,(145549999/5000000),(291100001/10000000),(258958489/50000000)⟩) (.leaf ⟨⟨173000000000000000000,6,2943,(-1)⟩,(543/4096),⟨1125899906842624,2940,0,0,0,(1425651761646959/100000000000000)⟩,0,4801742553781,(145999999/5000000),(292000001/10000000),(51924851/10000000)⟩)) (.split (.leaf ⟨⟨200000000000000000000,6,3015,(-1)⟩,(17/128),⟨1125899906842624,3012,0,0,0,(357366139236503/25000000000000)⟩,0,5201665610815,(146399999/5000000),(292800001/10000000),(521236313/100000000)⟩) (.leaf ⟨⟨230000000000000000000,6,3089,(-1)⟩,(543/4096),⟨1125899906842624,3084,0,0,0,(716831262492829/50000000000000)⟩,0,5691528743788,(146849999/5000000),(293700001/10000000),(130641929/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K12End15D2

namespace ClosedCusp.Dyadic247PriceJ5K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(547/2400),(11/48),(1121404518779/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨138000000000000000000,6,2873,(-1)⟩,(265/2048),⟨562949953421312,2862,0,0,0,(17769741994949/1250000000000)⟩,0,5149908173207,(146349999/5000000),(292700001/10000000),(503473193/100000000)⟩) (.leaf ⟨⟨205000000000000000000,6,2943,(-3/4)⟩,(275/2048),⟨562949953421312,2940,0,0,0,(712734723637577/50000000000000)⟩,0,5634897086566,(146799999/5000000),(293600001/10000000),(517306409/100000000)⟩)) (.split (.leaf ⟨⟨237000000000000000000,6,3015,(-3/4)⟩,(275/2048),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,6165559483446,(147249999/5000000),(294500001/10000000),(518626759/100000000)⟩) (.leaf ⟨⟨213000000000000000000,6,3089,(-1)⟩,(529/4096),⟨1125899906842624,3084,0,0,0,(716831262492829/50000000000000)⟩,0,6746196631441,(147699999/5000000),(295400001/10000000),(507442513/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K16End19D2

namespace ClosedCusp.Dyadic247PriceJ5K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/48),(553/2400),(2232408625277/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨164000000000000000000,6,2873,(-3/4)⟩,(539/4096),⟨562949953421312,2862,0,0,0,(17769741994949/1250000000000)⟩,0,6043473225868,(147149999/5000000),(294300001/10000000),(100322061/20000000)⟩) (.leaf ⟨⟨189000000000000000000,6,2943,(-3/4)⟩,(269/2048),⟨562949953421312,2940,0,0,0,(712734723637577/50000000000000)⟩,0,6612612988005,(147599999/5000000),(295200001/10000000),(25146109/5000000)⟩)) (.split (.leaf ⟨⟨170000000000000000000,6,3015,(-1)⟩,(517/4096),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,7235351079571,(148049999/5000000),(296100001/10000000),(245953041/50000000)⟩) (.leaf ⟨⟨252000000000000000000,6,3089,(-3/4)⟩,(537/4096),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,7916735084845,(148499999/5000000),(297000001/10000000),(50554597/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K20End23D2

namespace ClosedCusp.Dyadic247PriceJ5K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(553/2400),(139/600),(444439897133/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨151000000000000000000,6,2873,(-3/4)⟩,(527/4096),⟨562949953421312,2862,0,0,0,(17769741994949/1250000000000)⟩,0,7092081529104,(147949999/5000000),(295900001/10000000),(487481077/100000000)⟩) (.leaf ⟨⟨174000000000000000000,6,2943,(-3/4)⟩,(263/2048),⟨562949953421312,2940,0,0,0,(712734723637577/50000000000000)⟩,0,7759973227086,(148399999/5000000),(296800001/10000000),(122196023/25000000)⟩)) (.split (.leaf ⟨⟨201000000000000000000,6,3015,(-3/4)⟩,(263/2048),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,8490763147318,(148849999/5000000),(297700001/10000000),(98017421/20000000)⟩) (.leaf ⟨⟨232000000000000000000,6,3089,(-3/4)⟩,(525/4096),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,9290374684828,(149299999/5000000),(298600001/10000000),(491390117/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K24End27D2

namespace ClosedCusp.Dyadic247PriceJ5K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(559/2400),(110583847227/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨140000000000000000000,6,2873,(-3/4)⟩,(513/4096),⟨562949953421312,2862,0,0,0,(17769741994949/1250000000000)⟩,0,8322634772363,(148749999/5000000),(297500001/10000000),(473595947/100000000)⟩) (.leaf ⟨⟨161000000000000000000,6,2943,(-3/4)⟩,(1/8),⟨562949953421312,2940,0,0,0,(712734723637577/50000000000000)⟩,0,9106412940591,(149199999/5000000),(298400001/10000000),(237444849/50000000)⟩)) (.split (.leaf ⟨⟨186000000000000000000,6,3015,(-3/4)⟩,(1/8),⟨562949953421312,3012,0,0,0,(71463842774159/5000000000000)⟩,0,9964002856395,(149649999/5000000),(299300001/10000000),(119045859/25000000)⟩) (.leaf ⟨⟨214000000000000000000,6,3089,(-3/4)⟩,(1/8),⟨562949953421312,3084,0,0,0,(1433468788797321/100000000000000)⟩,0,10902355688233,(150099999/5000000),(300200001/10000000),(11936929/2500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle247.bank) cert ActualS8Row247.row 250 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row247.row ActualS8Row247.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle247.bank) (BucketOracle.proves DyadicOracle247.sound pe) pe cert _ _ _ 250 rfl rfl (S8RowBasis.geometry 43).1 (S8RowBasis.geometry 43).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic247PriceJ5K28End31D2
