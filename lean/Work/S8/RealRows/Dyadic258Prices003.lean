import S8.RealRows.ActualS8Row258
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle258

namespace ClosedCusp.Dyadic258PriceJ6K8End9D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(191/800),(383/1600),(2161633435481/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨937000000000000000000,6,4096,(-1/2)⟩,(465/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,81367740334634,(160149999/5000000),(320300001/10000000),(434032847/100000000)⟩) (.leaf ⟨⟨1300000000000000000000,6,4334,(-1/2)⟩,(465/4096),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,100381596039095,(161199999/5000000),(322400001/10000000),(218456101/50000000)⟩)) (.split (.leaf ⟨⟨1800000000000000000000,6,4585,(-1/2)⟩,(29/256),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,125083171003539,(162299999/5000000),(324600001/10000000),(219612661/50000000)⟩) (.leaf ⟨⟨2510000000000000000000,6,4852,(-1/2)⟩,(463/4096),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,155863228775592,(163399999/5000000),(326800001/10000000),(441538753/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K8End9D3

namespace ClosedCusp.Dyadic258PriceJ6K10End11D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(383/1600),(6/25),(2157245237847/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨898000000000000000000,6,4096,(-1/2)⟩,(115/1024),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,88144620830443,(160549999/5000000),(321100001/10000000),(427634607/100000000)⟩) (.leaf ⟨⟨1240000000000000000000,6,4334,(-1/2)⟩,(459/4096),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,109834960943263,(323299999/10000000),(323300001/10000000),(53742531/12500000)⟩)) (.split (.leaf ⟨⟨1730000000000000000000,6,4585,(-1/2)⟩,(229/2048),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,136862789036373,(162749999/5000000),(325500001/10000000),(432246159/100000000)⟩) (.leaf ⟨⟨2400000000000000000000,6,4852,(-1/2)⟩,(229/2048),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,168844620058662,(163799999/5000000),(327600001/10000000),(435112253/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K10End11D3

namespace ClosedCusp.Dyadic258PriceJ6K12End13D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(6/25),(77/320),(86123982889/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨861000000000000000000,6,4096,(-1/2)⟩,(455/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,95485927830731,(160949999/5000000),(321900001/10000000),(421292449/100000000)⟩) (.leaf ⟨⟨1190000000000000000000,6,4334,(-1/2)⟩,(227/2048),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,118982792768420,(162049999/5000000),(324100001/10000000),(1694361/400000)⟩)) (.split (.leaf ⟨⟨1660000000000000000000,6,4585,(-1/2)⟩,(453/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,148261689409030,(163149999/5000000),(326300001/10000000),(425888261/100000000)⟩) (.leaf ⟨⟨2300000000000000000000,6,4852,(-1/2)⟩,(113/1024),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,184745441210166,(328499999/10000000),(328500001/10000000),(53523309/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K12End13D3

namespace ClosedCusp.Dyadic258PriceJ6K14End15D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(77/320),(193/800),(134286611701/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨826000000000000000000,6,4096,(-1/2)⟩,(449/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,104478246688118,(161399999/5000000),(322800001/10000000),(414455741/100000000)⟩) (.leaf ⟨⟨1140000000000000000000,6,4334,(-1/2)⟩,(7/64),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(416745899/100000000)⟩)) (.split (.leaf ⟨⟨1590000000000000000000,6,4585,(-1/2)⟩,(447/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,162224127810050,(327199999/10000000),(327200001/10000000),(419036211/100000000)⟩) (.leaf ⟨⟨2200000000000000000000,6,4852,(-1/2)⟩,(223/2048),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,200132347274877,(329299999/10000000),(329300001/10000000),(84375177/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K14End15D3

namespace ClosedCusp.Dyadic258PriceJ6K16End17D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(193/800),(387/1600),(268065979361/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨792000000000000000000,6,4096,(-1/2)⟩,(443/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,113179933490593,(323599999/10000000),(323600001/10000000),(16329207/4000000)⟩) (.leaf ⟨⟨1090000000000000000000,6,4334,(-1/2)⟩,(443/4096),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,141030881492055,(325799999/10000000),(325800001/10000000),(102628017/25000000)⟩)) (.split (.leaf ⟨⟨1520000000000000000000,6,4585,(-1/2)⟩,(221/2048),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,175735299721476,(327999999/10000000),(328000001/10000000),(206397039/50000000)⟩) (.leaf ⟨⟨2110000000000000000000,6,4852,(-1/2)⟩,(441/4096),⟨4503599627370496,4832,0,0,0,(756283434124229/50000000000000)⟩,0,218979667725732,(330199999/10000000),(165100001/5000000),(415076203/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K16End17D3

namespace ClosedCusp.Dyadic258PriceJ6K18End19D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(387/1600),(97/400),(107021930721/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨759000000000000000000,6,4096,(-1/2)⟩,(219/2048),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,122606358270671,(324399999/10000000),(324400001/10000000),(201029969/50000000)⟩) (.leaf ⟨⟨1050000000000000000000,6,4334,(-1/2)⟩,(437/4096),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,154312363736884,(163349999/5000000),(326700001/10000000),(3230353/800000)⟩)) (.split (.leaf ⟨⟨1460000000000000000000,6,4585,(-1/2)⟩,(109/1024),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,192285045694467,(328899999/10000000),(328900001/10000000),(406067973/100000000)⟩) (.leaf ⟨⟨2020000000000000000000,6,4852,(-1/2)⟩,(435/4096),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,239601921079807,(331099999/10000000),(331100001/10000000),(408341897/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K18End19D3

namespace ClosedCusp.Dyadic258PriceJ6K20End21D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(97/400),(389/1600),(2135853885961/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨728000000000000000000,6,4096,(-1/2)⟩,(431/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,134152724238516,(162649999/5000000),(325300001/10000000),(197705153/50000000)⟩) (.leaf ⟨⟨1010000000000000000000,6,4334,(-1/2)⟩,(215/2048),⟨2251799813685248,4328,0,0,0,(373288910601807/25000000000000)⟩,0,167164588018521,(327499999/10000000),(327500001/10000000),(397675407/100000000)⟩)) (.split (.leaf ⟨⟨1400000000000000000000,6,4585,(-1/2)⟩,(429/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,208299903308104,(164849999/5000000),(329700001/10000000),(399940557/100000000)⟩) (.leaf ⟨⟨1940000000000000000000,6,4852,(-1/2)⟩,(107/1024),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,259557662495830,(331899999/10000000),(331900001/10000000),(402205733/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K20End21D3

namespace ClosedCusp.Dyadic258PriceJ6K22End23D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(389/1600),(39/160),(2131569702909/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨698000000000000000000,6,4096,(-1/2)⟩,(53/512),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,145325911260949,(163049999/5000000),(326100001/10000000),(389355087/100000000)⟩) (.leaf ⟨⟨968000000000000000000,6,4334,(-1/2)⟩,(423/4096),⟨1125899906842624,4328,0,0,0,(11663397742549/781250000000)⟩,0,181087236373675,(164149999/5000000),(328300001/10000000),(195805667/50000000)⟩)) (.split (.leaf ⟨⟨1340000000000000000000,6,4585,(-1/2)⟩,(211/2048),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,227916397498011,(330599999/10000000),(330600001/10000000),(98334807/25000000)⟩) (.leaf ⟨⟨1860000000000000000000,6,4852,(-1/2)⟩,(421/4096),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,284001319441575,(332799999/10000000),(332800001/10000000),(197797883/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K22End23D3
