import S8.RealRows.ActualS8Row258
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle258

namespace ClosedCusp.Dyadic258PriceJ4K48End49D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(351/1600),(1166483563523/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨622000000000000000000,6,4096,(-9/4)⟩,(535/4096),⟨18014398509481984,4094,0,0,0,(1484137757703387/100000000000000)⟩,0,5523318648472,(146699999/5000000),(293400001/10000000),(23359457/4000000)⟩) (.leaf ⟨⟨873000000000000000000,6,4334,(-9/4)⟩,(535/4096),⟨36028797018963968,4328,0,0,0,(186718685349871/12500000000000)⟩,0,6746196631441,(147699999/5000000),(295400001/10000000),(587938069/100000000)⟩)) (.split (.leaf ⟨⟨953000000000000000000,6,4585,(-5/2)⟩,(4113/32768),⟨36028797018963968,4584,0,0,0,(375865884826223/25000000000000)⟩,0,8239823172733,(148699999/5000000),(297400001/10000000),(289354063/50000000)⟩) (.leaf ⟨⟨1330000000000000000000,6,4852,(-5/2)⟩,(8227/65536),⟨72057594037927936,4832,0,0,0,(378282866781407/25000000000000)⟩,0,10064142749929,(149699999/5000000),(299400001/10000000),(582659683/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K48End49D3

namespace ClosedCusp.Dyadic258PriceJ4K50End51D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(351/1600),(11/50),(1163263163657/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨766000000000000000000,6,4096,(-2)⟩,(137/1024),⟨18014398509481984,4094,0,0,0,(1484137757703387/100000000000000)⟩,0,6043473225868,(147149999/5000000),(294300001/10000000),(735899/125000)⟩) (.leaf ⟨⟨1070000000000000000000,6,4334,(-2)⟩,(137/1024),⟨18014398509481984,4328,0,0,0,(746821716380729/50000000000000)⟩,0,7381514866942,(148149999/5000000),(296300001/10000000),(296327751/50000000)⟩)) (.split (.leaf ⟨⟨1170000000000000000000,6,4585,(-9/4)⟩,(33/256),⟨36028797018963968,4584,0,0,0,(375865884826223/25000000000000)⟩,0,9015802617883,(149149999/5000000),(298300001/10000000),(583382581/100000000)⟩) (.leaf ⟨⟨2110000000000000000000,6,4852,(-2)⟩,(137/1024),⟨36028797018963968,4832,0,0,0,(1513030204655427/100000000000000)⟩,0,11011926184510,(150149999/5000000),(300300001/10000000),(15013191/2500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K50End51D3

namespace ClosedCusp.Dyadic258PriceJ4K52End53D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(353/1600),(2320653638361/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨735000000000000000000,6,4096,(-2)⟩,(541/4096),⟨18014398509481984,4094,0,0,0,(1484137757703387/100000000000000)⟩,0,6546816389422,(147549999/5000000),(295100001/10000000),(580913/100000)⟩) (.leaf ⟨⟨1030000000000000000000,6,4334,(-2)⟩,(541/4096),⟨18014398509481984,4328,0,0,0,(746821716380729/50000000000000)⟩,0,7996299595209,(148549999/5000000),(297100001/10000000),(292417369/50000000)⟩)) (.split (.leaf ⟨⟨1440000000000000000000,6,4585,(-2)⟩,(541/4096),⟨36028797018963968,4584,0,0,0,(375865884826223/25000000000000)⟩,0,9766702380663,(149549999/5000000),(299100001/10000000),(294378157/50000000)⟩) (.leaf ⟨⟨2020000000000000000000,6,4852,(-2)⟩,(541/4096),⟨36028797018963968,4832,0,0,0,(1513030204655427/100000000000000)⟩,0,11929077225871,(150549999/5000000),(301100001/10000000),(59267773/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K52End53D3

namespace ClosedCusp.Dyadic258PriceJ4K54End55D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(353/1600),(177/800),(1157557039221/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨905000000000000000000,6,4096,(-7/4)⟩,(555/4096),⟨9007199254740992,4094,0,0,0,(185502156789869/12500000000000)⟩,0,7092081529104,(147949999/5000000),(295900001/10000000),(586327657/100000000)⟩) (.leaf ⟨⟨987000000000000000000,6,4334,(-2)⟩,(535/4096),⟨18014398509481984,4328,0,0,0,(746821716380729/50000000000000)⟩,0,8662287940744,(148949999/5000000),(297900001/10000000),(23083117/4000000)⟩)) (.split (.leaf ⟨⟨1380000000000000000000,6,4585,(-2)⟩,(267/2048),⟨36028797018963968,4584,0,0,0,(375865884826223/25000000000000)⟩,0,10686474581524,(149999999/5000000),(300000001/10000000),(290148779/50000000)⟩) (.leaf ⟨⟨1930000000000000000000,6,4852,(-2)⟩,(267/2048),⟨36028797018963968,4832,0,0,0,(1513030204655427/100000000000000)⟩,0,13052489528882,(150999999/5000000),(302000001/10000000),(584204173/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K54End55D3

namespace ClosedCusp.Dyadic258PriceJ4K56End57D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(71/320),(2308791398291/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨868000000000000000000,6,4096,(-7/4)⟩,(137/1024),⟨9007199254740992,4094,0,0,0,(185502156789869/12500000000000)⟩,0,7759973227086,(148399999/5000000),(296800001/10000000),(144467453/25000000)⟩) (.leaf ⟨⟨1210000000000000000000,6,4334,(-7/4)⟩,(137/1024),⟨18014398509481984,4328,0,0,0,(746821716380729/50000000000000)⟩,0,9478052702812,(149399999/5000000),(298800001/10000000),(14544043/2500000)⟩)) (.split (.leaf ⟨⟨1320000000000000000000,6,4585,(-2)⟩,(527/4096),⟨18014398509481984,4584,0,0,0,(1503348460361699/100000000000000)⟩,0,11576519713202,(150399999/5000000),(300800001/10000000),(114519071/20000000)⟩) (.leaf ⟨⟨1850000000000000000000,6,4852,(-2)⟩,(527/4096),⟨36028797018963968,4832,0,0,0,(1513030204655427/100000000000000)⟩,0,14139593107601,(151399999/5000000),(302800001/10000000),(36030433/6250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K56End57D3

namespace ClosedCusp.Dyadic258PriceJ4K58End59D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(71/320),(89/400),(92123004913/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨832000000000000000000,6,4096,(-7/4)⟩,(541/4096),⟨9007199254740992,4094,0,0,0,(185502156789869/12500000000000)⟩,0,8406278642406,(148799999/5000000),(297600001/10000000),(285085699/50000000)⟩) (.leaf ⟨⟨1160000000000000000000,6,4334,(-7/4)⟩,(541/4096),⟨18014398509481984,4328,0,0,0,(746821716380729/50000000000000)⟩,0,10267451919698,(149799999/5000000),(299600001/10000000),(114809699/20000000)⟩)) (.split (.leaf ⟨⟨1630000000000000000000,6,4585,(-7/4)⟩,(135/1024),⟨18014398509481984,4584,0,0,0,(1503348460361699/100000000000000)⟩,0,12666730164992,(150849999/5000000),(301700001/10000000),(577242389/100000000)⟩) (.leaf ⟨⟨2280000000000000000000,6,4852,(-7/4)⟩,(135/1024),⟨36028797018963968,4832,0,0,0,(1513030204655427/100000000000000)⟩,0,15471179160392,(151849999/5000000),(303700001/10000000),(11622383/2000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ4K58End59D3

namespace ClosedCusp.Dyadic258PriceJ5K2End3D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(67/300),(269/1200),(1144895527663/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨956000000000000000000,6,4096,(-3/2)⟩,(17/128),⟨9007199254740992,4094,0,0,0,(185502156789869/12500000000000)⟩,0,10267451919698,(149799999/5000000),(299600001/10000000),(282218817/50000000)⟩) (.leaf ⟨⟨1330000000000000000000,6,4334,(-3/2)⟩,(17/128),⟨9007199254740992,4328,0,0,0,(1493512838178007/100000000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(113655993/20000000)⟩)) (.split (.leaf ⟨⟨1870000000000000000000,6,4585,(-3/2)⟩,(17/128),⟨18014398509481984,4584,0,0,0,(1503348460361699/100000000000000)⟩,0,15317238355650,(151799999/5000000),(303600001/10000000),(71515267/12500000)⟩) (.leaf ⟨⟨2610000000000000000000,6,4852,(-3/2)⟩,(543/4096),⟨18014398509481984,4832,0,0,0,(756452909734777/50000000000000)⟩,0,18896540898493,(152849999/5000000),(305700001/10000000),(2247216/390625)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K2End3D3

namespace ClosedCusp.Dyadic258PriceJ5K6End7D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(539/2400),(541/2400),(569631293117/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1120000000000000000000,6,4096,(-5/4)⟩,(551/4096),⟨9007199254740992,4094,0,0,0,(185502156789869/12500000000000)⟩,0,12170060571117,(150649999/5000000),(301300001/10000000),(561511657/100000000)⟩) (.leaf ⟨⟨1220000000000000000000,6,4334,(-3/2)⟩,(531/4096),⟨9007199254740992,4328,0,0,0,(1493512838178007/100000000000000)⟩,0,14864545548538,(151649999/5000000),(303300001/10000000),(17265877/3125000)⟩)) (.split (.leaf ⟨⟨2200000000000000000000,6,4585,(-5/4)⟩,(275/2048),⟨9007199254740992,4584,0,0,0,(751603543586283/50000000000000)⟩,0,18155596931782,(152649999/5000000),(305300001/10000000),(113827357/20000000)⟩) (.leaf ⟨⟨2400000000000000000000,6,4852,(-3/2)⟩,(265/2048),⟨18014398509481984,4832,0,0,0,(756452909734777/50000000000000)⟩,0,22398161600158,(153699999/5000000),(307400001/10000000),(139866647/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ5K6End7D3
