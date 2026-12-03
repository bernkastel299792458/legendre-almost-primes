import S8.RealRows.ActualS8Row258
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle258

namespace ClosedCusp.Dyadic258PriceJ5K10End11D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(271/1200),(17/75),(2267277896269/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1030000000000000000000,6,4096,(-5/4)⟩,(269/2048),⟨4503599627370496,4094,0,0,0,(296773769137749/20000000000000)⟩,0,14281698380834,(151449999/5000000),(302900001/10000000),(546518791/100000000)⟩) (.leaf ⟨⟨1450000000000000000000,6,4334,(-5/4)⟩,(269/2048),⟨9007199254740992,4328,0,0,0,(1493512838178007/100000000000000)⟩,0,17619017951355,(152499999/5000000),(305000001/10000000),(549639907/100000000)⟩)) (.split (.leaf ⟨⟨2020000000000000000000,6,4585,(-5/4)⟩,(537/4096),⟨9007199254740992,4584,0,0,0,(751603543586283/50000000000000)⟩,0,21519917121859,(153499999/5000000),(307000001/10000000),(69177731/12500000)⟩) (.leaf ⟨⟨3630000000000000000000,6,4852,(-1)⟩,(139/1024),⟨18014398509481984,4832,0,0,0,(756452909734777/50000000000000)⟩,0,26548649605325,(154549999/5000000),(309100001/10000000),(113858737/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K10End11D3

namespace ClosedCusp.Dyadic258PriceJ5K14End15D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(109/480),(547/2400),(112774970509/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1220000000000000000000,6,4096,(-1)⟩,(543/4096),⟨4503599627370496,4094,0,0,0,(296773769137749/20000000000000)⟩,0,16928166375897,(152299999/5000000),(304600001/10000000),(543703759/100000000)⟩) (.leaf ⟨⟨1710000000000000000000,6,4334,(-1)⟩,(8673/65536),⟨9007199254740992,4328,0,0,0,(1493512838178007/100000000000000)⟩,0,20883907453242,(153349999/5000000),(306700001/10000000),(273399571/50000000)⟩)) (.split (.leaf ⟨⟨2380000000000000000000,6,4585,(-1)⟩,(271/2048),⟨9007199254740992,4584,0,0,0,(751603543586283/50000000000000)⟩,0,25507662164552,(308699999/10000000),(308700001/10000000),(550551473/100000000)⟩) (.leaf ⟨⟨3330000000000000000000,6,4852,(-1)⟩,(541/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,31468243173196,(155399999/5000000),(310800001/10000000),(27682341/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K14End15D3

namespace ClosedCusp.Dyadic258PriceJ5K18End19D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(137/600),(11/48),(448929852071/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1120000000000000000000,6,4096,(-1)⟩,(265/2048),⟨4503599627370496,4094,0,0,0,(296773769137749/20000000000000)⟩,0,20065037729309,(153149999/5000000),(306300001/10000000),(264196629/50000000)⟩) (.leaf ⟨⟨1570000000000000000000,6,4334,(-1)⟩,(265/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,24753796818853,(154199999/5000000),(308400001/10000000),(531469267/100000000)⟩)) (.split (.leaf ⟨⟨2190000000000000000000,6,4585,(-1)⟩,(529/4096),⟨9007199254740992,4584,0,0,0,(751603543586283/50000000000000)⟩,0,30234355709484,(155199999/5000000),(310400001/10000000),(267595081/50000000)⟩) (.leaf ⟨⟨3060000000000000000000,6,4852,(-1)⟩,(529/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,37299461295718,(156249999/5000000),(312500001/10000000),(269133001/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K18End19D3

namespace ClosedCusp.Dyadic258PriceJ5K22End23D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(551/2400),(553/2400),(2234362301837/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1030000000000000000000,6,4096,(-1)⟩,(259/2048),⟨4503599627370496,4094,0,0,0,(296773769137749/20000000000000)⟩,0,23783186562477,(307999999/10000000),(308000001/10000000),(102669797/20000000)⟩) (.leaf ⟨⟨1850000000000000000000,6,4334,(-3/4)⟩,(537/4096),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,29048849665247,(154999999/5000000),(310000001/10000000),(264690329/50000000)⟩)) (.split (.leaf ⟨⟨2010000000000000000000,6,4585,(-1)⟩,(517/4096),⟨9007199254740992,4584,0,0,0,(751603543586283/50000000000000)⟩,0,35836928498997,(156049999/5000000),(312100001/10000000),(260046597/50000000)⟩) (.leaf ⟨⟨2810000000000000000000,6,4852,(-1)⟩,(129/1024),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,44211232425451,(157099999/5000000),(314200001/10000000),(523148541/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K22End23D3

namespace ClosedCusp.Dyadic258PriceJ5K26End27D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(277/1200),(139/600),(2224055304637/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1220000000000000000000,6,4096,(-3/4)⟩,(263/2048),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,27909827977893,(154799999/5000000),(309600001/10000000),(511356591/100000000)⟩) (.leaf ⟨⟨1700000000000000000000,6,4334,(-3/4)⟩,(525/4096),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,34431742433493,(155849999/5000000),(311700001/10000000),(257193043/50000000)⟩)) (.split (.leaf ⟨⟨2370000000000000000000,6,4585,(-3/4)⟩,(131/1024),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,42477685206282,(156899999/5000000),(313800001/10000000),(517415601/100000000)⟩) (.leaf ⟨⟨3310000000000000000000,6,4852,(-3/4)⟩,(131/1024),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,52403788276740,(157949999/5000000),(315900001/10000000),(520445133/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K26End27D3

namespace ClosedCusp.Dyadic258PriceJ5K28End29D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(557/2400),(276904531901/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1190000000000000000000,6,4096,(-3/4)⟩,(129/1024),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,31468243173196,(155399999/5000000),(310800001/10000000),(250552319/50000000)⟩) (.leaf ⟨⟨1650000000000000000000,6,4334,(-3/4)⟩,(515/4096),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,38821681188156,(156449999/5000000),(312900001/10000000),(504120179/100000000)⟩)) (.split (.leaf ⟨⟨2310000000000000000000,6,4585,(-3/4)⟩,(257/2048),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,47893456332463,(157499999/5000000),(315000001/10000000),(126783923/25000000)⟩) (.leaf ⟨⟨3220000000000000000000,6,4852,(-3/4)⟩,(513/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,59085106292856,(158549999/5000000),(317100001/10000000),(510151177/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K28End29D3

namespace ClosedCusp.Dyadic258PriceJ5K30End31D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(557/2400),(559/2400),(221315946489/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1120000000000000000000,6,4096,(-3/4)⟩,(511/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,33081654501713,(155649999/5000000),(311300001/10000000),(248322117/50000000)⟩) (.leaf ⟨⟨1560000000000000000000,6,4334,(-3/4)⟩,(255/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,40812111345833,(156699999/5000000),(313400001/10000000),(499652371/100000000)⟩)) (.split (.leaf ⟨⟨2180000000000000000000,6,4585,(-3/4)⟩,(255/2048),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,50349006347866,(157749999/5000000),(315500001/10000000),(251330231/50000000)⟩) (.leaf ⟨⟨3040000000000000000000,6,4852,(-3/4)⟩,(509/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,62114464471985,(158799999/5000000),(317600001/10000000),(126417127/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K30End31D3

namespace ClosedCusp.Dyadic258PriceJ5K32End33D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(7/30),(2205319752441/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1090000000000000000000,6,4096,(-3/4)⟩,(503/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,36928325454759,(156199999/5000000),(312400001/10000000),(487183757/100000000)⟩) (.leaf ⟨⟨1520000000000000000000,6,4334,(-3/4)⟩,(251/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,46015527048734,(314599999/10000000),(314600001/10000000),(244783317/50000000)⟩)) (.split (.leaf ⟨⟨2120000000000000000000,6,4585,(-3/4)⟩,(501/4096),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,56768346137369,(158349999/5000000),(316700001/10000000),(123140017/25000000)⟩) (.leaf ⟨⟨2950000000000000000000,6,4852,(-3/4)⟩,(501/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,70033863129702,(159399999/5000000),(318800001/10000000),(495553413/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K32End33D3
