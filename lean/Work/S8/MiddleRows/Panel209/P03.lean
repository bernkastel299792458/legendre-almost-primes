import HeightSplit
import S8.IndependentCutTree
import S8.MiddleRows.Panel209.B00
import S8.MiddleRows.Panel209.Bank


namespace ClosedCusp.Panel209Panel474
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (35425966666666666666666693/99840000000000000000000000) (445254666666666666666667/1248000000000000000000000) 1887865805266000000 3662006000000 5472686135000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨264000000000000,4,1620,(0)⟩,(1989/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨275000000000000,4,1634,(0)⟩,(497/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨286000000000000,4,1648,(0)⟩,(3973/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨297000000000000,4,1663,(0)⟩,(3971/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨264000000000000,4,1620,(0)⟩,(1981/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨275000000000000,4,1634,(0)⟩,(3959/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨286000000000000,4,1648,(0)⟩,(3957/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨297000000000000,4,1663,(0)⟩,(1977/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel474

namespace ClosedCusp.Panel209Panel480
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (445254666666666666666667/1248000000000000000000000) (11938260000000000000000009/33280000000000000000000000) 1887243916915000000 3602374000000 5442898781000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨238000000000000,4,1620,(0)⟩,(1973/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨247000000000000,4,1634,(0)⟩,(493/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨257000000000000,4,1648,(0)⟩,(3941/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨267000000000000,4,1663,(0)⟩,(1969/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨238000000000000,4,1620,(0)⟩,(3929/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨247000000000000,4,1634,(0)⟩,(1963/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨257000000000000,4,1648,(0)⟩,(981/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨267000000000000,4,1663,(0)⟩,(3921/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel480

namespace ClosedCusp.Panel209Panel486
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (11938260000000000000000009/33280000000000000000000000) (18004593333333333333333347/49920000000000000000000000) 1886623570291000000 3544029000000 5413433934000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨214000000000000,4,1620,(0)⟩,(3913/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨222000000000000,4,1634,(0)⟩,(1955/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨231000000000000,4,1648,(0)⟩,(977/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨240000000000000,4,1663,(0)⟩,(3905/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨214000000000000,4,1620,(0)⟩,(487/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨222000000000000,4,1634,(0)⟩,(1947/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨231000000000000,4,1648,(0)⟩,(3891/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨240000000000000,4,1663,(0)⟩,(3889/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel486

namespace ClosedCusp.Panel209Panel492
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (18004593333333333333333347/49920000000000000000000000) (36203593333333333333333361/99840000000000000000000000) 1885999195182000000 3486938000000 5384286382000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨192000000000000,4,1620,(0)⟩,(3879/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨200000000000000,4,1634,(0)⟩,(3877/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨208000000000000,4,1648,(0)⟩,(1937/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨216000000000000,4,1663,(0)⟩,(3871/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨192000000000000,4,1620,(0)⟩,(3863/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨200000000000000,4,1634,(0)⟩,(965/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨208000000000000,4,1648,(0)⟩,(1929/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨216000000000000,4,1663,(0)⟩,(3855/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel492

namespace ClosedCusp.Panel209Panel498
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (36203593333333333333333361/99840000000000000000000000) (3033166666666666666666669/8320000000000000000000000) 1885382021627000000 3431067000000 5355451028000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨173000000000000,4,1620,(0)⟩,(1923/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨180000000000000,4,1634,(0)⟩,(3843/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨187000000000000,4,1648,(0)⟩,(3841/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨194000000000000,4,1663,(0)⟩,(1919/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨173000000000000,4,1620,(0)⟩,(957/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨180000000000000,4,1634,(0)⟩,(1913/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨187000000000000,4,1648,(0)⟩,(3823/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨194000000000000,4,1663,(0)⟩,(3821/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel498

namespace ClosedCusp.Panel209Panel504
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (3033166666666666666666669/8320000000000000000000000) (7318481333333333333333339/19968000000000000000000000) 1884760752088000000 3376382000000 5326922884000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨155000000000000,4,1620,(0)⟩,(953/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨162000000000000,4,1634,(0)⟩,(3809/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨168000000000000,4,1648,(0)⟩,(3807/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨175000000000000,4,1663,(0)⟩,(951/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨155000000000000,4,1620,(0)⟩,(3795/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨162000000000000,4,1634,(0)⟩,(237/4096),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨168000000000000,4,1648,(0)⟩,(1895/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨175000000000000,4,1663,(0)⟩,(3787/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel504

namespace ClosedCusp.Panel209Panel510
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (7318481333333333333333339/19968000000000000000000000) (18393406666666666666666681/49920000000000000000000000) 1884136249503000000 3322854000000 5298697065000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨140000000000000,4,1620,(0)⟩,(3777/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨145000000000000,4,1634,(0)⟩,(3775/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨151000000000000,4,1648,(0)⟩,(943/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨157000000000000,4,1663,(0)⟩,(3769/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨140000000000000,4,1620,(0)⟩,(235/4096),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨145000000000000,4,1634,(0)⟩,(3757/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨151000000000000,4,1648,(0)⟩,(3755/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨157000000000000,4,1663,(0)⟩,(469/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel510

namespace ClosedCusp.Panel209Panel516
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (18393406666666666666666681/49920000000000000000000000) (12327073333333333333333343/33280000000000000000000000) 1883518712987000000 3270451000000 5270768790000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨126000000000000,4,1620,(0)⟩,(3743/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨131000000000000,4,1634,(0)⟩,(935/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨136000000000000,4,1648,(0)⟩,(3737/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨141000000000000,4,1663,(0)⟩,(3735/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨126000000000000,4,1620,(0)⟩,(3725/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨131000000000000,4,1634,(0)⟩,(3723/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨136000000000000,4,1648,(0)⟩,(465/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨141000000000000,4,1663,(0)⟩,(3717/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel516

namespace ClosedCusp.Panel209Panel522
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (12327073333333333333333343/33280000000000000000000000) (4646953333333333333333337/12480000000000000000000000) 1882892390088000000 3219145000000 5243133381000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨113000000000000,4,1620,(0)⟩,(3707/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨117000000000000,4,1634,(0)⟩,(463/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨122000000000000,4,1648,(0)⟩,(1851/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨127000000000000,4,1663,(0)⟩,(3699/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨113000000000000,4,1620,(0)⟩,(3689/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨117000000000000,4,1634,(0)⟩,(3687/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨122000000000000,4,1648,(0)⟩,(921/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨127000000000000,4,1663,(0)⟩,(3681/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel522

namespace ClosedCusp.Panel209Panel528
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (4646953333333333333333337/12480000000000000000000000) (37370033333333333333333363/99840000000000000000000000) 1882273416482000000 3168906000000 5215786254000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨102000000000000,4,1620,(0)⟩,(459/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨106000000000000,4,1634,(0)⟩,(3669/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨110000000000000,4,1648,(0)⟩,(1833/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨114000000000000,4,1663,(0)⟩,(229/4096),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨102000000000000,4,1620,(0)⟩,(1827/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨106000000000000,4,1634,(0)⟩,(3651/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨110000000000000,4,1648,(0)⟩,(3649/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨114000000000000,4,1663,(0)⟩,(1823/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel528

namespace ClosedCusp.Panel209Panel534
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (37370033333333333333333363/99840000000000000000000000) (1252148000000000000000001/3328000000000000000000000) 1881651724232000000 3119706000000 5188722921000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨91800000000000,4,1620,(0)⟩,(909/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨95400000000000,4,1634,(0)⟩,(3633/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨99100000000000,4,1648,(0)⟩,(1815/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨102000000000000,4,1663,(0)⟩,(907/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨91800000000000,4,1620,(0)⟩,(3617/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨95400000000000,4,1634,(0)⟩,(1807/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨99100000000000,4,1648,(0)⟩,(903/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨102000000000000,4,1663,(0)⟩,(3609/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel534

namespace ClosedCusp.Panel209Panel540
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (1252148000000000000000001/3328000000000000000000000) (2904526666666666666666669/7680000000000000000000000) 1881025700599000000 3071521000000 5161938988000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨82600000000000,4,1620,(0)⟩,(3599/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨85800000000000,4,1634,(0)⟩,(899/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨89100000000000,4,1648,(0)⟩,(3593/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨92500000000000,4,1663,(0)⟩,(3591/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨82600000000000,4,1620,(0)⟩,(3581/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨85800000000000,4,1634,(0)⟩,(1789/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨89100000000000,4,1648,(0)⟩,(3575/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨92500000000000,4,1663,(0)⟩,(893/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel540

namespace ClosedCusp.Panel209Panel546
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (2904526666666666666666669/7680000000000000000000000) (9488313333333333333333341/24960000000000000000000000) 1880390953557000000 3024322000000 5135430151000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨74300000000000,4,1620,(0)⟩,(1781/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨77200000000000,4,1634,(0)⟩,(445/8192),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨80100000000000,4,1648,(0)⟩,(3557/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨83200000000000,4,1663,(0)⟩,(1777/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨74300000000000,4,1620,(0)⟩,(443/8192),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨77200000000000,4,1634,(0)⟩,(3541/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨80100000000000,4,1648,(0)⟩,(1769/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨83200000000000,4,1663,(0)⟩,(221/4096),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel546

namespace ClosedCusp.Panel209Panel552
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (9488313333333333333333341/24960000000000000000000000) (12715886666666666666666677/33280000000000000000000000) 1879758980657000000 2978086000000 5109192192000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨66800000000000,4,1620,(0)⟩,(3525/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨69400000000000,4,1634,(0)⟩,(3523/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨72100000000000,4,1648,(0)⟩,(55/1024),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨74800000000000,4,1663,(0)⟩,(3517/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨66800000000000,4,1620,(0)⟩,(1753/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨69400000000000,4,1634,(0)⟩,(3503/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨72100000000000,4,1648,(0)⟩,(3501/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨74800000000000,4,1663,(0)⟩,(1749/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel552

namespace ClosedCusp.Panel209Panel558
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (12715886666666666666666677/33280000000000000000000000) (19171033333333333333333349/49920000000000000000000000) 1879123729279000000 2932787000000 5083220981000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨60100000000000,4,1620,(0)⟩,(3487/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨62400000000000,4,1634,(0)⟩,(871/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨64800000000000,4,1648,(0)⟩,(1741/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨67300000000000,4,1663,(0)⟩,(3479/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨60100000000000,4,1620,(0)⟩,(867/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨62400000000000,4,1634,(0)⟩,(3465/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨64800000000000,4,1648,(0)⟩,(1731/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨67300000000000,4,1663,(0)⟩,(865/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel558

namespace ClosedCusp.Panel209Panel564
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (19171033333333333333333349/49920000000000000000000000) (7707294666666666666666673/19968000000000000000000000) 1878485457530000000 2888402000000 5057512471000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨54100000000000,4,1620,(0)⟩,(3449/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨56100000000000,4,1634,(0)⟩,(1723/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨58300000000000,4,1648,(0)⟩,(3443/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨60500000000000,4,1663,(0)⟩,(215/4096),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨54100000000000,4,1620,(0)⟩,(3429/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨56100000000000,4,1634,(0)⟩,(3427/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨58300000000000,4,1648,(0)⟩,(107/2048),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨60500000000000,4,1663,(0)⟩,(3421/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel564

namespace ClosedCusp.Panel209Panel570
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (7707294666666666666666673/19968000000000000000000000) (403446666666666666666667/1040000000000000000000000) 1877853406637000000 2844908000000 5032062695000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨48600000000000,4,1620,(0)⟩,(1705/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨50500000000000,4,1634,(0)⟩,(3407/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨52400000000000,4,1648,(0)⟩,(851/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨54400000000000,4,1663,(0)⟩,(1701/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨48600000000000,4,1620,(0)⟩,(3391/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨50500000000000,4,1634,(0)⟩,(847/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨52400000000000,4,1648,(0)⟩,(3385/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨54400000000000,4,1663,(0)⟩,(1691/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel570

namespace ClosedCusp.Panel209Panel576
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (403446666666666666666667/1040000000000000000000000) (38925286666666666666666699/99840000000000000000000000) 1877213946851000000 2802284000000 5006867768000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨43800000000000,4,1620,(0)⟩,(3371/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨45400000000000,4,1634,(0)⟩,(421/8192),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨47100000000000,4,1648,(0)⟩,(3365/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨48900000000000,4,1663,(0)⟩,(1681/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨43800000000000,4,1620,(0)⟩,(3351/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨45400000000000,4,1634,(0)⟩,(837/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨47100000000000,4,1648,(0)⟩,(1673/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨48900000000000,4,1663,(0)⟩,(3343/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel576

namespace ClosedCusp.Panel209Panel582
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (38925286666666666666666699/99840000000000000000000000) (19559846666666666666666683/49920000000000000000000000) 1876580609840000000 2760506000000 4981923881000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨39400000000000,4,1620,(0)⟩,(3331/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨40800000000000,4,1634,(0)⟩,(3329/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨42400000000000,4,1648,(0)⟩,(1663/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨44000000000000,4,1663,(0)⟩,(3323/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨39400000000000,4,1620,(0)⟩,(3311/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨40800000000000,4,1634,(0)⟩,(3309/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨42400000000000,4,1648,(0)⟩,(1653/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨44000000000000,4,1663,(0)⟩,(3303/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel582

namespace ClosedCusp.Panel209Panel588
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (19559846666666666666666683/49920000000000000000000000) (13104700000000000000000011/33280000000000000000000000) 1874503153456000000 2719555000000 4957227299000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨35400000000000,4,1620,(0)⟩,(3291/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨35400000000000,4,1620,(0)⟩,(1641/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨35400000000000,4,1620,(0)⟩,(3271/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨35400000000000,4,1620,(0)⟩,(3261/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel588

namespace ClosedCusp.Panel209Panel594
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (13104700000000000000000011/33280000000000000000000000) (395085066666666666666667/998400000000000000000000) 1873864430203000000 2679410000000 4932774364000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨31800000000000,4,1620,(0)⟩,(3251/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨31800000000000,4,1620,(0)⟩,(3241/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨31800000000000,4,1620,(0)⟩,(1615/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨31800000000000,4,1620,(0)⟩,(805/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel594

namespace ClosedCusp.Panel209Panel600
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (395085066666666666666667/998400000000000000000000) (39702913333333333333333367/99840000000000000000000000) 1873223201097000000 2640051000000 4908561488000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨28600000000000,4,1620,(0)⟩,(1605/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨28600000000000,4,1620,(0)⟩,(25/512),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨28600000000000,4,1620,(0)⟩,(1595/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨28600000000000,4,1620,(0)⟩,(3179/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel600

namespace ClosedCusp.Panel209Panel606
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (39702913333333333333333367/99840000000000000000000000) (6649553333333333333333339/16640000000000000000000000) 1872583595165000000 2601460000000 4884585152000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨25800000000000,4,1620,(0)⟩,(3169/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨25800000000000,4,1620,(0)⟩,(1579/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨25800000000000,4,1620,(0)⟩,(787/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨25800000000000,4,1620,(0)⟩,(3137/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel606

namespace ClosedCusp.Panel209Panel612
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (6649553333333333333333339/16640000000000000000000000) (40091726666666666666666701/99840000000000000000000000) 1871938065907000000 2563616000000 4860841907000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨23200000000000,4,1620,(0)⟩,(1563/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨23200000000000,4,1620,(0)⟩,(779/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨23200000000000,4,1620,(0)⟩,(3105/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨23200000000000,4,1620,(0)⟩,(3095/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel612

namespace ClosedCusp.Panel209Panel618
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (40091726666666666666666701/99840000000000000000000000) (387366666666666666666667/960000000000000000000000) 1871298985234000000 2526504000000 4837328371000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨20800000000000,4,1620,(0)⟩,(771/16384),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨20800000000000,4,1620,(0)⟩,(3073/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨20800000000000,4,1620,(0)⟩,(3063/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨20800000000000,4,1620,(0)⟩,(3051/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel618

namespace ClosedCusp.Panel209Panel624
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (387366666666666666666667/960000000000000000000000) (2698702666666666666666669/6656000000000000000000000) 1870657775562000000 2490104000000 4814041227000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨18700000000000,4,1620,(0)⟩,(3041/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨18700000000000,4,1620,(0)⟩,(1515/32768),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨18700000000000,4,1620,(0)⟩,(3019/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨18700000000000,4,1620,(0)⟩,(3009/65536),⟨268435456,1619,0,0,0,(1299442139/100000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel624

namespace ClosedCusp.Panel209Panel630
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (2698702666666666666666669/6656000000000000000000000) (20337473333333333333333351/49920000000000000000000000) 1870004519836000000 2454400000000 4790977219000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨16900000000000,4,1620,(0)⟩,(2997/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨16900000000000,4,1620,(0)⟩,(1493/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨16900000000000,4,1620,(0)⟩,(2975/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨16900000000000,4,1620,(0)⟩,(741/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel630

namespace ClosedCusp.Panel209Panel636
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (20337473333333333333333351/49920000000000000000000000) (40869353333333333333333369/99840000000000000000000000) 1869352387479000000 2419375000000 4768133157000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨15200000000000,4,1620,(0)⟩,(2953/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨15200000000000,4,1620,(0)⟩,(1471/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨15200000000000,4,1620,(0)⟩,(2931/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨15200000000000,4,1620,(0)⟩,(365/8192),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel636

namespace ClosedCusp.Panel209Panel642
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (40869353333333333333333369/99840000000000000000000000) (3421980000000000000000003/8320000000000000000000000) 1868698368071000000 2385014000000 4745505909000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨13600000000000,4,1620,(0)⟩,(727/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨13600000000000,4,1620,(0)⟩,(2897/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨13600000000000,4,1620,(0)⟩,(1443/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨13600000000000,4,1620,(0)⟩,(1437/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel642

namespace ClosedCusp.Panel209Panel648
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (3421980000000000000000003/8320000000000000000000000) (41258166666666666666666703/99840000000000000000000000) 1868045638699000000 2351300000000 4723092403000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨12300000000000,4,1620,(0)⟩,(2863/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨12300000000000,4,1620,(0)⟩,(713/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨12300000000000,4,1620,(0)⟩,(355/8192),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨12300000000000,4,1620,(0)⟩,(2829/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel648

namespace ClosedCusp.Panel209Panel654
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (41258166666666666666666703/99840000000000000000000000) (4145257333333333333333337/9984000000000000000000000) 1867395018408000000 2318219000000 4700889625000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨11000000000000,4,1620,(0)⟩,(1409/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨11000000000000,4,1620,(0)⟩,(1403/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨11000000000000,4,1620,(0)⟩,(1397/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨11000000000000,4,1620,(0)⟩,(2783/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel654

namespace ClosedCusp.Panel209Panel660
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (4145257333333333333333337/9984000000000000000000000) (13882326666666666666666679/33280000000000000000000000) 1866738569546000000 2285755000000 4678894616000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨9950000000000,4,1620,(0)⟩,(2771/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨9950000000000,4,1620,(0)⟩,(2759/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨9950000000000,4,1620,(0)⟩,(687/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨9950000000000,4,1620,(0)⟩,(171/4096),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel660

namespace ClosedCusp.Panel209Panel666
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (13882326666666666666666679/33280000000000000000000000) (2615086666666666666666669/6240000000000000000000000) 1866084211969000000 2253895000000 4657104475000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨8950000000000,4,1620,(0)⟩,(681/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨8950000000000,4,1620,(0)⟩,(339/8192),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨8950000000000,4,1620,(0)⟩,(2701/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨8950000000000,4,1620,(0)⟩,(21/512),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel666

namespace ClosedCusp.Panel209Panel672
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (2615086666666666666666669/6240000000000000000000000) (42035793333333333333333371/99840000000000000000000000) 1865431641742000000 2222624000000 4635516351000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨8050000000000,4,1620,(0)⟩,(2677/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨8050000000000,4,1620,(0)⟩,(2665/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨8050000000000,4,1620,(0)⟩,(2653/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨8050000000000,4,1620,(0)⟩,(165/4096),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel672

namespace ClosedCusp.Panel209Panel678
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (42035793333333333333333371/99840000000000000000000000) (7038366666666666666666673/16640000000000000000000000) 1864774358748000000 2191929000000 4614127448000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨7240000000000,4,1620,(0)⟩,(657/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨7240000000000,4,1620,(0)⟩,(2617/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨7240000000000,4,1620,(0)⟩,(651/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨7240000000000,4,1620,(0)⟩,(81/2048),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel678

namespace ClosedCusp.Panel209Panel684
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (7038366666666666666666673/16640000000000000000000000) (8484921333333333333333341/19968000000000000000000000) 1864122111555000000 2161796000000 4592935022000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨6520000000000,4,1620,(0)⟩,(645/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨6520000000000,4,1620,(0)⟩,(321/8192),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨6520000000000,4,1620,(0)⟩,(2555/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨6520000000000,4,1620,(0)⟩,(2543/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel684

namespace ClosedCusp.Panel209Panel690
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (8484921333333333333333341/19968000000000000000000000) (10654753333333333333333343/24960000000000000000000000) 1863465624047000000 2132214000000 4571936378000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨5860000000000,4,1620,(0)⟩,(1265/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨5860000000000,4,1620,(0)⟩,(1259/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨5860000000000,4,1620,(0)⟩,(1253/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨5860000000000,4,1620,(0)⟩,(2493/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel690

namespace ClosedCusp.Panel209Panel696
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (10654753333333333333333343/24960000000000000000000000) (1097780000000000000000001/2560000000000000000000000) 1862811112068000000 2103168000000 4551128869000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨5270000000000,4,1620,(0)⟩,(155/4096),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨5270000000000,4,1620,(0)⟩,(617/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨5270000000000,4,1620,(0)⟩,(2455/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨5270000000000,4,1620,(0)⟩,(2443/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel696

namespace ClosedCusp.Panel209Panel702
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (1097780000000000000000001/2560000000000000000000000) (21503913333333333333333353/49920000000000000000000000) 1862158548707000000 2074648000000 4530509898000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨4740000000000,4,1620,(0)⟩,(1215/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨4740000000000,4,1620,(0)⟩,(2417/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨4740000000000,4,1620,(0)⟩,(601/16384),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨4740000000000,4,1620,(0)⟩,(2391/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel702

namespace ClosedCusp.Panel209Panel708
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (21503913333333333333333353/49920000000000000000000000) (43202233333333333333333373/99840000000000000000000000) 1861504890930000000 2046641000000 4510076915000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨4270000000000,4,1620,(0)⟩,(2379/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨4270000000000,4,1620,(0)⟩,(1183/32768),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨4270000000000,4,1620,(0)⟩,(2353/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨4270000000000,4,1620,(0)⟩,(2339/65536),⟨67108864,1619,0,0,0,(257586783/20000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel708

namespace ClosedCusp.Panel209Panel714
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (43202233333333333333333373/99840000000000000000000000) (361638666666666666666667/832000000000000000000000) 1860842325459000000 2019136000000 4489827412000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨3840000000000,4,1620,(0)⟩,(1163/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨3840000000000,4,1620,(0)⟩,(2313/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨3840000000000,4,1620,(0)⟩,(575/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨3840000000000,4,1620,(0)⟩,(2287/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel714

namespace ClosedCusp.Panel209Panel720
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (361638666666666666666667/832000000000000000000000) (43591046666666666666666707/99840000000000000000000000) 1860180397150000000 1992122000000 4469758932000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨3450000000000,4,1620,(0)⟩,(1137/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨3450000000000,4,1620,(0)⟩,(2261/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨3450000000000,4,1620,(0)⟩,(2247/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨3450000000000,4,1620,(0)⟩,(1117/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel720

namespace ClosedCusp.Panel209Panel726
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (43591046666666666666666707/99840000000000000000000000) (21892726666666666666666687/49920000000000000000000000) 1859514817543000000 1965587000000 4449869056000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨3100000000000,4,1620,(0)⟩,(555/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨3100000000000,4,1620,(0)⟩,(2207/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨3100000000000,4,1620,(0)⟩,(1097/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨3100000000000,4,1620,(0)⟩,(545/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel726

namespace ClosedCusp.Panel209Panel732
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (21892726666666666666666687/49920000000000000000000000) (14659953333333333333333347/33280000000000000000000000) 1858853606685000000 1939522000000 4430155411000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨2790000000000,4,1620,(0)⟩,(2167/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨2790000000000,4,1620,(0)⟩,(2153/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨2790000000000,4,1620,(0)⟩,(2139/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨2790000000000,4,1620,(0)⟩,(1063/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel732

namespace ClosedCusp.Panel209Panel738
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (14659953333333333333333347/33280000000000000000000000) (11043566666666666666666677/24960000000000000000000000) 1858189038466000000 1913915000000 4410615666000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨2510000000000,4,1620,(0)⟩,(33/1024),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨2510000000000,4,1620,(0)⟩,(1049/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨2510000000000,4,1620,(0)⟩,(521/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨2510000000000,4,1620,(0)⟩,(1035/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel738

namespace ClosedCusp.Panel209Panel744
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (11043566666666666666666677/24960000000000000000000000) (354949386666666666666667/798720000000000000000000) 1857523848718000000 1888757000000 4391247529000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨2260000000000,4,1620,(0)⟩,(257/8192),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨2260000000000,4,1620,(0)⟩,(1021/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨2260000000000,4,1620,(0)⟩,(507/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨2260000000000,4,1620,(0)⟩,(1007/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel744

namespace ClosedCusp.Panel209Panel750
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (354949386666666666666667/798720000000000000000000) (7427180000000000000000007/16640000000000000000000000) 1856860624112000000 1864039000000 4372048749000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨2030000000000,4,1620,(0)⟩,(125/4096),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨2030000000000,4,1620,(0)⟩,(993/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨2030000000000,4,1620,(0)⟩,(493/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨2030000000000,4,1620,(0)⟩,(1957/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel750

namespace ClosedCusp.Panel209Panel756
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (7427180000000000000000007/16640000000000000000000000) (44757486666666666666666709/99840000000000000000000000) 1856196768853000000 1839749000000 4353017115000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1830000000000,4,1620,(0)⟩,(1943/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1830000000000,4,1620,(0)⟩,(1929/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1830000000000,4,1620,(0)⟩,(957/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1830000000000,4,1620,(0)⟩,(475/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel756

namespace ClosedCusp.Panel209Panel762
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (44757486666666666666666709/99840000000000000000000000) (351186666666666666666667/780000000000000000000000) 1855532823694000000 1815880000000 4334150453000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1640000000000,4,1620,(0)⟩,(1885/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1640000000000,4,1620,(0)⟩,(1871/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1640000000000,4,1620,(0)⟩,(29/1024),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1640000000000,4,1620,(0)⟩,(921/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel762

namespace ClosedCusp.Panel209Panel768
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (351186666666666666666667/780000000000000000000000) (15048766666666666666666681/33280000000000000000000000) 1854870412139000000 1792422000000 4315446628000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1480000000000,4,1620,(0)⟩,(1827/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1480000000000,4,1620,(0)⟩,(453/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1480000000000,4,1620,(0)⟩,(1797/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1480000000000,4,1620,(0)⟩,(891/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel768

namespace ClosedCusp.Panel209Panel774
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (15048766666666666666666681/33280000000000000000000000) (348774666666666666666667/768000000000000000000000) 1854205919469000000 1769366000000 4296903541000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1330000000000,4,1620,(0)⟩,(1767/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1330000000000,4,1620,(0)⟩,(219/8192),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1330000000000,4,1620,(0)⟩,(1737/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1330000000000,4,1620,(0)⟩,(861/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel774

namespace ClosedCusp.Panel209Panel780
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (348774666666666666666667/768000000000000000000000) (17051366666666666666666683/37440000000000000000000000) 1852979282089000000 1746704000000 2854379048000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1240000000000,4,1620,(0)⟩,(1707/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1240000000000,4,1620,(0)⟩,(1697/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1240000000000,4,1620,(0)⟩,(1687/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1240000000000,4,1620,(0)⟩,(1677/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel780

namespace ClosedCusp.Panel209Panel784
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (17051366666666666666666683/37440000000000000000000000) (68399873333333333333333399/149760000000000000000000000) 1852537466076000000 1731811000000 2846254752000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1150000000000,4,1620,(0)⟩,(1667/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1150000000000,4,1620,(0)⟩,(1657/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1150000000000,4,1620,(0)⟩,(1647/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1150000000000,4,1620,(0)⟩,(409/16384),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel784

namespace ClosedCusp.Panel209Panel788
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (68399873333333333333333399/149760000000000000000000000) (3810793333333333333333337/8320000000000000000000000) 1852094397185000000 1717086000000 2838176573000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1070000000000,4,1620,(0)⟩,(813/32768),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1070000000000,4,1620,(0)⟩,(101/4096),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1070000000000,4,1620,(0)⟩,(1605/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1070000000000,4,1620,(0)⟩,(1595/65536),⟨16777216,1619,0,0,0,(158927291/12500000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel788

namespace ClosedCusp.Panel209Panel792
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (3810793333333333333333337/8320000000000000000000000) (68788686666666666666666733/149760000000000000000000000) 1851650069560000000 1702528000000 2830144119000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨1000000000000,4,1620,(0)⟩,(1585/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨1000000000000,4,1620,(0)⟩,(787/32768),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨1000000000000,4,1620,(0)⟩,(391/16384),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨1000000000000,4,1620,(0)⟩,(1553/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel792

namespace ClosedCusp.Panel209Panel796
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (68788686666666666666666733/149760000000000000000000000) (344915466666666666666667/748800000000000000000000) 1851202133875000000 1688134000000 2822157002000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨937000000000,4,1620,(0)⟩,(1543/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨937000000000,4,1620,(0)⟩,(383/16384),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨937000000000,4,1620,(0)⟩,(761/32768),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨937000000000,4,1620,(0)⟩,(1511/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel796

namespace ClosedCusp.Panel209Panel800
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (344915466666666666666667/748800000000000000000000) (23059166666666666666666689/49920000000000000000000000) 1850755156637000000 1673902000000 2814214841000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨873000000000,4,1620,(0)⟩,(1501/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨873000000000,4,1620,(0)⟩,(745/32768),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨873000000000,4,1620,(0)⟩,(185/8192),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨873000000000,4,1620,(0)⟩,(1469/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel800

namespace ClosedCusp.Panel209Panel804
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (23059166666666666666666689/49920000000000000000000000) (34685953333333333333333367/74880000000000000000000000) 1850304971026000000 1659829000000 2806317256000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨813000000000,3,1620,(0)⟩,(729/32768),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨813000000000,3,1620,(0)⟩,(181/8192),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨813000000000,3,1620,(0)⟩,(1437/65536),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨813000000000,3,1620,(0)⟩,(713/32768),⟨4194304,1619,0,0,0,(624024497/50000000)⟩,0,0,(0),(0),(0)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel804
