import S8.RealRows.ActualS8Row258
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle258

namespace ClosedCusp.Dyadic258PriceJ5K34End35D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/30),(281/1200),(220336395933/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1320000000000000000000,6,4096,(-1/2)⟩,(259/2048),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,39211845570585,(156499999/5000000),(313000001/10000000),(494122427/100000000)⟩) (.leaf ⟨⟨1440000000000000000000,6,4334,(-3/4)⟩,(249/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,48374793570843,(157549999/5000000),(315100001/10000000),(485176913/100000000)⟩)) (.split (.leaf ⟨⟨2000000000000000000000,6,4585,(-3/4)⟩,(249/2048),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,59678921483285,(158599999/5000000),(317200001/10000000),(122040663/25000000)⟩) (.leaf ⟨⟨2790000000000000000000,6,4852,(-3/4)⟩,(497/4096),⟨9007199254740992,4832,0,0,0,(1512753356840383/100000000000000)⟩,0,74364515366873,(159699999/5000000),(319400001/10000000),(245271123/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K34End35D3

namespace ClosedCusp.Dyadic258PriceJ5K36End41D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(281/1200),(283/1200),(439905965519/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨925000000000000000000,6,4096,(-3/4)⟩,(491/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,43771323312664,(157049999/5000000),(314100001/10000000),(47289813/10000000)⟩) (.leaf ⟨⟨1280000000000000000000,6,4334,(-3/4)⟩,(245/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,53999721226107,(316199999/10000000),(316200001/10000000),(475868533/100000000)⟩)) (.split (.leaf ⟨⟨1790000000000000000000,6,4585,(-3/4)⟩,(489/4096),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,67287796078057,(159199999/5000000),(318400001/10000000),(478240001/100000000)⟩) (.leaf ⟨⟨3200000000000000000000,6,4852,(-1/2)⟩,(127/1024),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,83011477724342,(160249999/5000000),(320500001/10000000),(246504251/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K36End41D2

namespace ClosedCusp.Dyadic258PriceJ5K38End39D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(563/2400),(113/480),(548405561537/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨951000000000000000000,6,4096,(-3/4)⟩,(487/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,46477990784039,(157349999/5000000),(314700001/10000000),(467994547/100000000)⟩) (.leaf ⟨⟨1320000000000000000000,6,4334,(-3/4)⟩,(243/2048),⟨4503599627370496,4328,0,0,0,(1493352381154689/100000000000000)⟩,0,57338877501141,(158399999/5000000),(316800001/10000000),(470957167/100000000)⟩)) (.split (.leaf ⟨⟨2360000000000000000000,6,4585,(-1/2)⟩,(505/4096),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,70737715155705,(159449999/5000000),(318900001/10000000),(60708361/12500000)⟩) (.leaf ⟨⟨3290000000000000000000,6,4852,(-1/2)⟩,(63/512),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,88144620830443,(160549999/5000000),(321100001/10000000),(244012063/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K38End39D3

namespace ClosedCusp.Dyadic258PriceJ5K40End41D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(113/480),(283/1200),(2185866413341/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1180000000000000000000,6,4096,(-1/2)⟩,(499/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,51882361871213,(157899999/5000000),(315800001/10000000),(470503567/100000000)⟩) (.leaf ⟨⟨1650000000000000000000,6,4334,(-1/2)⟩,(249/2048),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(236724097/50000000)⟩)) (.split (.leaf ⟨⟨2300000000000000000000,6,4585,(-1/2)⟩,(497/4096),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,79756551125976,(160049999/5000000),(320100001/10000000),(95159453/20000000)⟩) (.leaf ⟨⟨3200000000000000000000,6,4852,(-1/2)⟩,(31/256),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,98393907261936,(322199999/10000000),(322200001/10000000),(119685447/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K40End41D3

namespace ClosedCusp.Dyadic258PriceJ5K42End43D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(283/1200),(227714460833333333333333725901/962490880000000000000001664000),(2184176406079/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1120000000000000000000,6,4096,(-1/2)⟩,(495/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,54542427446927,(158149999/5000000),(316300001/10000000),(93243701/20000000)⟩) (.leaf ⟨⟨1570000000000000000000,6,4334,(-1/2)⟩,(247/2048),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,67964049671367,(159249999/5000000),(318500001/10000000),(234281531/50000000)⟩)) (.split (.leaf ⟨⟨1700000000000000000000,6,4585,(-3/4)⟩,(237/2048),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,83845756945376,(160299999/5000000),(320600001/10000000),(459929003/100000000)⟩) (.leaf ⟨⟨3030000000000000000000,6,4852,(-1/2)⟩,(123/1024),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,104478246688118,(161399999/5000000),(322800001/10000000),(236922469/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K42End43D3

namespace ClosedCusp.Dyadic258PriceJ6K2End3D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(379/1600),(19/80),(1087715410619/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1060000000000000000000,6,4096,(-1/2)⟩,(121/1024),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,62738725218272,(158849999/5000000),(317700001/10000000),(227366011/50000000)⟩) (.leaf ⟨⟨1470000000000000000000,6,4334,(-1/2)⟩,(483/4096),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,78177265601205,(319899999/10000000),(319900001/10000000),(457065857/100000000)⟩)) (.split (.leaf ⟨⟨2050000000000000000000,6,4585,(-1/2)⟩,(241/2048),⟨4503599627370496,4584,0,0,0,(751516893546747/50000000000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(459400199/100000000)⟩) (.leaf ⟨⟨2850000000000000000000,6,4852,(-1/2)⟩,(481/4096),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(92463359/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K2End3D3

namespace ClosedCusp.Dyadic258PriceJ6K4End5D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(381/1600),(2170477406819/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1010000000000000000000,6,4096,(-1/2)⟩,(477/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(13986741/3125000)⟩) (.leaf ⟨⟨1410000000000000000000,6,4334,(-1/2)⟩,(119/1024),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(450480223/100000000)⟩)) (.split (.leaf ⟨⟨1960000000000000000000,6,4585,(-1/2)⟩,(475/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,105528270523995,(322899999/10000000),(322900001/10000000),(90561507/20000000)⟩) (.leaf ⟨⟨2730000000000000000000,6,4852,(-1/2)⟩,(237/2048),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,131496322319080,(162549999/5000000),(325100001/10000000),(227567641/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K4End5D3

namespace ClosedCusp.Dyadic258PriceJ6K6End7D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(381/1600),(191/800),(2165951383269/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨977000000000000000000,6,4096,(-1/2)⟩,(471/4096),⟨2251799813685248,4094,0,0,0,(1483686453653571/100000000000000)⟩,0,74364515366873,(159699999/5000000),(319400001/10000000),(1764237/400000)⟩) (.leaf ⟨⟨1350000000000000000000,6,4334,(-1/2)⟩,(235/2048),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,92663892180068,(160799999/5000000),(321600001/10000000),(443379467/100000000)⟩)) (.split (.leaf ⟨⟨1880000000000000000000,6,4585,(-1/2)⟩,(469/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,115466319811242,(161899999/5000000),(323800001/10000000),(55712507/12500000)⟩) (.leaf ⟨⟨2620000000000000000000,6,4852,(-1/2)⟩,(469/4096),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,142448265415078,(162949999/5000000),(325900001/10000000),(448591799/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K6End7D3
