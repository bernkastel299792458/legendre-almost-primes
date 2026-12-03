import HeightSplit
import S8.IndependentCutTree
import S8.MiddleRows.Panel209.B00
import S8.MiddleRows.Panel209.Bank


namespace ClosedCusp.Panel209Panel246
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (28038513333333333333333347/99840000000000000000000000) (4705486666666666666666669/16640000000000000000000000) 1977276535458000000 7386168000000 6909632287000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(6635/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(52603553/50000000)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(6627/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(104880627/100000000)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(1655/16384),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(104554601/100000000)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(6613/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(104229027/100000000)⟩)
private def w4 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(3303/32768),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(51951953/50000000)⟩)
private def w5 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(6599/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(51789619/50000000)⟩)
private def w6 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(6591/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(103255023/100000000)⟩)
private def w7 : MovingMix.Tree := (.leaf ⟨⟨14700000000000000,5,1620,(0)⟩,(823/8192),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(51465631/50000000)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w4 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w5 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w6 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w7 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel246

namespace ClosedCusp.Panel209Panel252
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (4705486666666666666666669/16640000000000000000000000) (28427326666666666666666681/99840000000000000000000000) 1971117525171000000 7234637000000 6862216698000000
private def w0 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(811/8192),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(96939883/100000000)⟩)
private def w1 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(6481/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(19325229/20000000)⟩)
private def w2 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(3237/32768),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(4815643/5000000)⟩)
private def w3 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(3233/32768),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(9600003/10000000)⟩)
private def w4 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(6459/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(95687653/100000000)⟩)
private def w5 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(1613/16384),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(9537573/10000000)⟩)
private def w6 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(6445/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(47532131/50000000)⟩)
private def w7 : MovingMix.Tree := (.leaf ⟨⟨13200000000000000,5,1620,(0)⟩,(3219/32768),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,22175296168523,(153649999/5000000),(307300001/10000000),(94753249/100000000)⟩)
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w4 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w5 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · apply Height226.join_halves
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w6 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w7 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel252

namespace ClosedCusp.Panel209Panel258
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (28427326666666666666666681/99840000000000000000000000) (7155433333333333333333337/24960000000000000000000000) 1964610189059000000 7087223000000 6815447431000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨11900000000000000,5,1620,(0)⟩,(6315/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(340016/390625)⟩) (.leaf ⟨⟨13000000000000000,5,1648,(0)⟩,(6311/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(43631991/50000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨11900000000000000,5,1620,(0)⟩,(6301/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(10806237/12500000)⟩) (.leaf ⟨⟨13000000000000000,5,1648,(0)⟩,(6297/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(10833543/12500000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨11900000000000000,5,1620,(0)⟩,(6287/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(85857513/100000000)⟩) (.leaf ⟨⟨13000000000000000,5,1648,(0)⟩,(6283/65536),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(86074527/100000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨11900000000000000,5,1620,(0)⟩,(6273/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(42633473/50000000)⟩) (.leaf ⟨⟨13000000000000000,5,1648,(0)⟩,(3135/32768),⟨68719476736,1619,0,0,0,(329507019/25000000)⟩,0,29340795457986,(310099999/10000000),(310100001/10000000),(21370633/25000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel258

namespace ClosedCusp.Panel209Panel264
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (7155433333333333333333337/24960000000000000000000000) (1921076000000000000000001/6656000000000000000000000) 1958897538803000000 6943787000000 6769311361000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨10700000000000000,5,1620,(0)⟩,(3089/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,33749948252950,(155749999/5000000),(311500001/10000000),(15914871/20000000)⟩) (.leaf ⟨⟨11700000000000000,5,1648,(0)⟩,(1543/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,36560882477120,(156149999/5000000),(312300001/10000000),(79549367/100000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨10700000000000000,5,1620,(0)⟩,(6165/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,33749948252950,(155749999/5000000),(311500001/10000000),(9875671/12500000)⟩) (.leaf ⟨⟨11700000000000000,5,1648,(0)⟩,(3079/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,36560882477120,(156149999/5000000),(312300001/10000000),(39489907/50000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨10700000000000000,5,1620,(0)⟩,(6151/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,33749948252950,(155749999/5000000),(311500001/10000000),(78438201/100000000)⟩) (.leaf ⟨⟨11700000000000000,5,1648,(0)⟩,(3/32),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,36560882477120,(156149999/5000000),(312300001/10000000),(39206043/50000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨10700000000000000,5,1620,(0)⟩,(3069/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,33749948252950,(155749999/5000000),(311500001/10000000),(9734107/12500000)⟩) (.leaf ⟨⟨11700000000000000,5,1648,(0)⟩,(6131/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,36560882477120,(156149999/5000000),(312300001/10000000),(15569237/20000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel264

namespace ClosedCusp.Panel209Panel270
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (1921076000000000000000001/6656000000000000000000000) (14505273333333333333333341/49920000000000000000000000) 1953590614601000000 6804195000000 6723795714000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨9660000000000000,5,1620,(0)⟩,(6047/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,41636570684340,(156799999/5000000),(313600001/10000000),(72452249/100000000)⟩) (.leaf ⟨⟨10500000000000000,5,1648,(0)⟩,(755/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,45104358564680,(157199999/5000000),(314400001/10000000),(72432427/100000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨9660000000000000,5,1620,(0)⟩,(3017/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,41636570684340,(156799999/5000000),(313600001/10000000),(71908373/100000000)⟩) (.leaf ⟨⟨10500000000000000,5,1648,(0)⟩,(6027/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,45104358564680,(157199999/5000000),(314400001/10000000),(4493/6250)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨9660000000000000,5,1620,(0)⟩,(6021/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,41636570684340,(156799999/5000000),(313600001/10000000),(35683161/50000000)⟩) (.leaf ⟨⟨10500000000000000,5,1648,(0)⟩,(3007/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,45104358564680,(157199999/5000000),(314400001/10000000),(71345403/100000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨9660000000000000,5,1620,(0)⟩,(6007/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,41636570684340,(156799999/5000000),(313600001/10000000),(35413049/50000000)⟩) (.leaf ⟨⟨10500000000000000,5,1648,(0)⟩,(375/4096),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,45104358564680,(157199999/5000000),(314400001/10000000),(35402319/50000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel270

namespace ClosedCusp.Panel209Panel276
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (14505273333333333333333341/49920000000000000000000000) (29204953333333333333333349/99840000000000000000000000) 1948547667279000000 6668320000000 6678888061000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨8690000000000000,5,1620,(0)⟩,(185/2048),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,51366123745108,(157849999/5000000),(315700001/10000000),(65674071/100000000)⟩) (.leaf ⟨⟨9480000000000000,5,1648,(0)⟩,(2957/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,55644257569668,(316499999/10000000),(316500001/10000000),(2626359/4000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨8690000000000000,5,1620,(0)⟩,(5907/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,51366123745108,(157849999/5000000),(315700001/10000000),(32577603/50000000)⟩) (.leaf ⟨⟨9480000000000000,5,1648,(0)⟩,(5901/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,55644257569668,(316499999/10000000),(316500001/10000000),(2605583/4000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨8690000000000000,5,1620,(0)⟩,(2947/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,51366123745108,(157849999/5000000),(315700001/10000000),(64638171/100000000)⟩) (.leaf ⟨⟨9480000000000000,5,1648,(0)⟩,(23/256),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,55644257569668,(316499999/10000000),(316500001/10000000),(6462201/10000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨8690000000000000,5,1620,(0)⟩,(5881/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,51366123745108,(157849999/5000000),(315700001/10000000),(64122969/100000000)⟩) (.leaf ⟨⟨9480000000000000,5,1648,(0)⟩,(5875/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,55644257569668,(316499999/10000000),(316500001/10000000),(64106281/100000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel276

namespace ClosedCusp.Panel209Panel282
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (29204953333333333333333349/99840000000000000000000000) (612486666666666666666667/2080000000000000000000000) 1943743213370000000 6536039000000 6634576298000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨7810000000000000,4,1620,(0)⟩,(5795/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(59032117/100000000)⟩) (.leaf ⟨⟨8520000000000000,5,1648,(0)⟩,(181/2048),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(59225401/100000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨7810000000000000,4,1620,(0)⟩,(2891/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(58538999/100000000)⟩) (.leaf ⟨⟨8520000000000000,5,1648,(0)⟩,(5779/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(5873093/10000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨7810000000000000,4,1620,(0)⟩,(5769/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(29023859/50000000)⟩) (.leaf ⟨⟨8520000000000000,5,1648,(0)⟩,(2883/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(582383/1000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨7810000000000000,4,1620,(0)⟩,(5757/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,64006131539252,(317899999/10000000),(317900001/10000000),(57558273/100000000)⟩) (.leaf ⟨⟨8520000000000000,5,1648,(0)⟩,(5753/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,68647099726281,(159299999/5000000),(318600001/10000000),(57747511/100000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel282

namespace ClosedCusp.Panel209Panel288
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (612486666666666666666667/2080000000000000000000000) (29593766666666666666666683/99840000000000000000000000) 1939170096436000000 6407233000000 6590848644000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨7030000000000000,4,1620,(0)⟩,(5677/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,78962960182680,(159999999/5000000),(320000001/10000000),(52942193/100000000)⟩) (.leaf ⟨⟨7660000000000000,4,1648,(0)⟩,(2837/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(6641019/12500000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨7030000000000000,4,1620,(0)⟩,(177/2048),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,78962960182680,(159999999/5000000),(320000001/10000000),(1639809/3125000)⟩) (.leaf ⟨⟨7660000000000000,4,1648,(0)⟩,(2831/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(10531703/20000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨7030000000000000,4,1620,(0)⟩,(1413/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,78962960182680,(159999999/5000000),(320000001/10000000),(203154/390625)⟩) (.leaf ⟨⟨7660000000000000,4,1648,(0)⟩,(5649/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(52190723/100000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨7030000000000000,4,1620,(0)⟩,(5639/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,78962960182680,(159999999/5000000),(320000001/10000000),(51542801/100000000)⟩) (.leaf ⟨⟨7660000000000000,4,1648,(0)⟩,(1409/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,84688420811976,(320699999/10000000),(320700001/10000000),(25862389/50000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel288

namespace ClosedCusp.Panel209Panel294
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (29593766666666666666666683/99840000000000000000000000) (595763466666666666666667/1996800000000000000000000) 1934725896096000000 6281790000000 6547693625000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨6320000000000000,4,1620,(0)⟩,(1391/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(47185363/100000000)⟩) (.leaf ⟨⟨6890000000000000,4,1648,(0)⟩,(5559/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,105528270523995,(322899999/10000000),(322900001/10000000),(11795559/25000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨6320000000000000,4,1620,(0)⟩,(347/4096),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(46741777/100000000)⟩) (.leaf ⟨⟨6890000000000000,4,1648,(0)⟩,(2773/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,105528270523995,(322899999/10000000),(322900001/10000000),(46738163/100000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨6320000000000000,4,1620,(0)⟩,(5539/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(11575009/25000000)⟩) (.leaf ⟨⟨6890000000000000,4,1648,(0)⟩,(2767/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,105528270523995,(322899999/10000000),(322900001/10000000),(2314797/5000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨6320000000000000,4,1620,(0)⟩,(5527/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,97414871526611,(322099999/10000000),(322100001/10000000),(22930071/50000000)⟩) (.leaf ⟨⟨6890000000000000,4,1648,(0)⟩,(5521/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,105528270523995,(322899999/10000000),(322900001/10000000),(45855569/100000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel294

namespace ClosedCusp.Panel209Panel300
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (595763466666666666666667/1996800000000000000000000) (9994193333333333333333339/33280000000000000000000000) 1930621327707000000 6159600000000 6505100066000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨5690000000000000,4,1620,(0)⟩,(341/4096),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(8351643/20000000)⟩) (.leaf ⟨⟨6200000000000000,4,1648,(0)⟩,(2725/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(20879101/50000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨5690000000000000,4,1620,(0)⟩,(1361/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(20669627/50000000)⟩) (.leaf ⟨⟨6200000000000000,4,1648,(0)⟩,(2719/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(41338771/100000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨5690000000000000,4,1620,(0)⟩,(679/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(40922143/100000000)⟩) (.leaf ⟨⟨6200000000000000,4,1648,(0)⟩,(2713/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(10230299/25000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨5690000000000000,4,1620,(0)⟩,(5419/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,120178589715885,(324199999/10000000),(324200001/10000000),(8101377/20000000)⟩) (.leaf ⟨⟨6200000000000000,4,1648,(0)⟩,(2707/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,130187912050632,(162499999/5000000),(325000001/10000000),(20252739/50000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel300

namespace ClosedCusp.Panel209Panel306
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (9994193333333333333333339/33280000000000000000000000) (580326666666666666666667/1920000000000000000000000) 1926744272767000000 6040559000000 6463057079000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨5120000000000000,4,1620,(0)⟩,(669/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,148261689409030,(163149999/5000000),(326300001/10000000),(18328697/50000000)⟩) (.leaf ⟨⟨5570000000000000,4,1648,(0)⟩,(2673/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,160609970768444,(327099999/10000000),(327100001/10000000),(3666013/10000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨5120000000000000,4,1620,(0)⟩,(1335/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,148261689409030,(163149999/5000000),(326300001/10000000),(36262967/100000000)⟩) (.leaf ⟨⟨5570000000000000,4,1648,(0)⟩,(2667/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,160609970768444,(327099999/10000000),(327100001/10000000),(36265251/100000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨5120000000000000,4,1620,(0)⟩,(333/4096),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,148261689409030,(163149999/5000000),(326300001/10000000),(35870397/100000000)⟩) (.leaf ⟨⟨5570000000000000,4,1648,(0)⟩,(2661/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,160609970768444,(327099999/10000000),(327100001/10000000),(35872233/100000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨5120000000000000,4,1620,(0)⟩,(1329/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,148261689409030,(163149999/5000000),(326300001/10000000),(8869921/25000000)⟩) (.leaf ⟨⟨5570000000000000,4,1648,(0)⟩,(5311/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,160609970768444,(327099999/10000000),(327100001/10000000),(17740539/50000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel306

namespace ClosedCusp.Panel209Panel312
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (580326666666666666666667/1920000000000000000000000) (30371393333333333333333351/99840000000000000000000000) 1923081334093000000 5924566000000 6421554060000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨4600000000000000,4,1620,(0)⟩,(1313/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,182907193356042,(328399999/10000000),(164200001/5000000),(31879607/100000000)⟩) (.leaf ⟨⟨5010000000000000,4,1648,(0)⟩,(2623/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(31884749/100000000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨4600000000000000,4,1620,(0)⟩,(655/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,182907193356042,(328399999/10000000),(164200001/5000000),(15754813/50000000)⟩) (.leaf ⟨⟨5010000000000000,4,1648,(0)⟩,(5235/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(15757167/50000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨4600000000000000,4,1620,(0)⟩,(1307/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,182907193356042,(328399999/10000000),(164200001/5000000),(15570753/50000000)⟩) (.leaf ⟨⟨5010000000000000,4,1648,(0)⟩,(5223/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(6229157/20000000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨4600000000000000,4,1620,(0)⟩,(5217/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,182907193356042,(328399999/10000000),(164200001/5000000),(30775249/100000000)⟩) (.leaf ⟨⟨5010000000000000,4,1648,(0)⟩,(5211/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(15389551/50000000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel312

namespace ClosedCusp.Panel209Panel318
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (30371393333333333333333351/99840000000000000000000000) (5094300000000000000000003/16640000000000000000000000) 1919645122733000000 5811524000000 6380580671000000
private def w0 : MovingMix.Tree := (.split (.leaf ⟨⟨4140000000000000,4,1620,(0)⟩,(2577/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,227916397498011,(330599999/10000000),(330600001/10000000),(13641547/50000000)⟩) (.leaf ⟨⟨4510000000000000,4,1648,(0)⟩,(161/2048),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(1714303/6250000)⟩))
private def w1 : MovingMix.Tree := (.split (.leaf ⟨⟨4140000000000000,4,1620,(0)⟩,(5143/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,227916397498011,(330599999/10000000),(330600001/10000000),(26938273/100000000)⟩) (.leaf ⟨⟨4510000000000000,4,1648,(0)⟩,(1285/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(27082809/100000000)⟩))
private def w2 : MovingMix.Tree := (.split (.leaf ⟨⟨4140000000000000,4,1620,(0)⟩,(1283/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,227916397498011,(330599999/10000000),(330600001/10000000),(26595319/100000000)⟩) (.leaf ⟨⟨4510000000000000,4,1648,(0)⟩,(5129/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(334233/1250000)⟩))
private def w3 : MovingMix.Tree := (.split (.leaf ⟨⟨4140000000000000,4,1620,(0)⟩,(5/64),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,227916397498011,(330599999/10000000),(330600001/10000000),(3281779/12500000)⟩) (.leaf ⟨⟨4510000000000000,4,1648,(0)⟩,(5117/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,244442200958604,(165649999/5000000),(331300001/10000000),(3299543/12500000)⟩))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · apply Height226.join_halves
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w2 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w3 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel318

namespace ClosedCusp.Panel209Panel324
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (5094300000000000000000003/16640000000000000000000000) (6152041333333333333333337/19968000000000000000000000) 1917316887627000000 5701339000000 6340126838000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3720000000000000,4,1620,(0)⟩,(79/1024),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,281175459097676,(332699999/10000000),(166350001/5000000),(22638051/100000000)⟩) (.leaf ⟨⟨3880000000000000,4,1634,(0)⟩,(5053/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,292650447267352,(333099999/10000000),(333100001/10000000),(11321449/50000000)⟩)) (.split (.leaf ⟨⟨4050000000000000,4,1648,(0)⟩,(5051/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,304593738588081,(333499999/10000000),(333500001/10000000),(22647753/100000000)⟩) (.leaf ⟨⟨4230000000000000,4,1663,(0)⟩,(631/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,317024444874014,(333899999/10000000),(333900001/10000000),(2831577/12500000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3720000000000000,4,1620,(0)⟩,(2517/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,281175459097676,(332699999/10000000),(166350001/5000000),(22005583/100000000)⟩) (.leaf ⟨⟨3880000000000000,4,1634,(0)⟩,(5031/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,292650447267352,(333099999/10000000),(333100001/10000000),(11005017/50000000)⟩)) (.split (.leaf ⟨⟨4050000000000000,4,1648,(0)⟩,(5029/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,304593738588081,(333499999/10000000),(333500001/10000000),(22014493/100000000)⟩) (.leaf ⟨⟨4230000000000000,4,1663,(0)⟩,(2513/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,317024444874014,(333899999/10000000),(333900001/10000000),(22018961/100000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel324

namespace ClosedCusp.Panel209Panel330
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (6152041333333333333333337/19968000000000000000000000) (3869326666666666666666669/12480000000000000000000000) 1914325700291000000 5593922000000 6300182743000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3350000000000000,4,1620,(0)⟩,(2485/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,346879994887065,(167399999/5000000),(334800001/10000000),(18860769/100000000)⟩) (.leaf ⟨⟨3490000000000000,4,1634,(0)⟩,(4967/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,361036436030260,(335199999/10000000),(167600001/5000000),(9433149/50000000)⟩)) (.split (.leaf ⟨⟨3650000000000000,4,1648,(0)⟩,(4965/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,375770612496316,(335599999/10000000),(335600001/10000000),(18871833/100000000)⟩) (.leaf ⟨⟨3800000000000000,4,1663,(0)⟩,(4963/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,391106102111038,(335999999/10000000),(336000001/10000000),(18877373/100000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3350000000000000,4,1620,(0)⟩,(1237/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,346879994887065,(167399999/5000000),(334800001/10000000),(18276611/100000000)⟩) (.leaf ⟨⟨3490000000000000,4,1634,(0)⟩,(2473/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,361036436030260,(335199999/10000000),(167600001/5000000),(18281763/100000000)⟩)) (.split (.leaf ⟨⟨3650000000000000,4,1648,(0)⟩,(4943/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,375770612496316,(335599999/10000000),(335600001/10000000),(18286921/100000000)⟩) (.leaf ⟨⟨3800000000000000,4,1663,(0)⟩,(4941/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,391106102111038,(335999999/10000000),(336000001/10000000),(4573021/25000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel330

namespace ClosedCusp.Panel209Panel336
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (3869326666666666666666669/12480000000000000000000000) (10383006666666666666666673/33280000000000000000000000) 1911532709549000000 5489187000000 6260738809000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3010000000000000,4,1620,(0)⟩,(4889/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,427938239130080,(336899999/10000000),(336900001/10000000),(3078697/20000000)⟩) (.leaf ⟨⟨3140000000000000,4,1634,(0)⟩,(2443/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,445402729975506,(168649999/5000000),(337300001/10000000),(15399553/100000000)⟩)) (.split (.leaf ⟨⟨3280000000000000,4,1648,(0)⟩,(1221/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,463579960213212,(337699999/10000000),(168850001/5000000),(15405621/100000000)⟩) (.leaf ⟨⟨3420000000000000,4,1663,(0)⟩,(2441/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,482499017289590,(338099999/10000000),(338100001/10000000),(15411691/100000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨3010000000000000,4,1620,(0)⟩,(1217/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,427938239130080,(336899999/10000000),(336900001/10000000),(58037/390625)⟩) (.leaf ⟨⟨3140000000000000,4,1634,(0)⟩,(4865/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,445402729975506,(168649999/5000000),(337300001/10000000),(7431591/50000000)⟩)) (.split (.leaf ⟨⟨3280000000000000,4,1648,(0)⟩,(4863/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,463579960213212,(337699999/10000000),(168850001/5000000),(14868891/100000000)⟩) (.leaf ⟨⟨3420000000000000,4,1663,(0)⟩,(4861/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,482499017289590,(338099999/10000000),(338100001/10000000),(14874603/100000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel336

namespace ClosedCusp.Panel209Panel342
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (10383006666666666666666673/33280000000000000000000000) (15671713333333333333333343/49920000000000000000000000) 1908935168867000000 5387050000000 6221785703000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2710000000000000,4,1620,(0)⟩,(1203/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,527938016631303,(338999999/10000000),(339000001/10000000),(6116609/50000000)⟩) (.leaf ⟨⟨2830000000000000,4,1634,(0)⟩,(2405/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,549483575815620,(339399999/10000000),(339400001/10000000),(12239681/100000000)⟩)) (.split (.leaf ⟨⟨2950000000000000,4,1648,(0)⟩,(601/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,571908425950657,(169899999/5000000),(339800001/10000000),(95673/781250)⟩) (.leaf ⟨⟨3070000000000000,4,1663,(0)⟩,(4805/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,595248451580857,(340199999/10000000),(170100001/5000000),(3063151/25000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2710000000000000,4,1620,(0)⟩,(599/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,527938016631303,(338999999/10000000),(339000001/10000000),(2349037/20000000)⟩) (.leaf ⟨⟨2830000000000000,4,1634,(0)⟩,(4789/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,549483575815620,(339399999/10000000),(339400001/10000000),(11751309/100000000)⟩)) (.split (.leaf ⟨⟨2950000000000000,4,1648,(0)⟩,(4787/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,571908425950657,(169899999/5000000),(339800001/10000000),(11757433/100000000)⟩) (.leaf ⟨⟨3070000000000000,4,1663,(0)⟩,(4785/65536),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,595248451580857,(340199999/10000000),(170100001/5000000),(2352711/20000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel342

namespace ClosedCusp.Panel209Panel348
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (15671713333333333333333343/49920000000000000000000000) (31537833333333333333333353/99840000000000000000000000) 1906485714947000000 5287431000000 6183314318000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2440000000000000,4,1620,(0)⟩,(1185/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,651305548135117,(341099999/10000000),(341100001/10000000),(1875407/20000000)⟩) (.leaf ⟨⟨2540000000000000,4,1634,(0)⟩,(2369/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,677885831790309,(341499999/10000000),(341500001/10000000),(9383759/100000000)⟩)) (.split (.leaf ⟨⟨2650000000000000,4,1648,(0)⟩,(2367/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,712641781603974,(341999999/10000000),(342000001/10000000),(930419/10000000)⟩) (.leaf ⟨⟨2760000000000000,4,1663,(0)⟩,(1183/16384),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,741725244433074,(342399999/10000000),(342400001/10000000),(9310947/100000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2440000000000000,4,1620,(0)⟩,(295/4096),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,651305548135117,(341099999/10000000),(341100001/10000000),(4468411/50000000)⟩) (.leaf ⟨⟨2540000000000000,4,1634,(0)⟩,(2359/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,677885831790309,(341499999/10000000),(341500001/10000000),(8943227/100000000)⟩)) (.split (.leaf ⟨⟨2650000000000000,4,1648,(0)⟩,(2357/32768),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,712641781603974,(341999999/10000000),(342000001/10000000),(2216223/25000000)⟩) (.leaf ⟨⟨2760000000000000,4,1663,(0)⟩,(589/8192),⟨17179869184,1619,0,0,0,(1315828949/100000000)⟩,0,741725244433074,(342399999/10000000),(342400001/10000000),(887133/10000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel348

namespace ClosedCusp.Panel209Panel354
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (31537833333333333333333353/99840000000000000000000000) (528870666666666666666667/1664000000000000000000000) 1904283090986000000 5190254000000 6145315775000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2190000000000000,4,1620,(0)⟩,(4671/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,811576688033628,(343299999/10000000),(343300001/10000000),(421589/6250000)⟩) (.leaf ⟨⟨2290000000000000,4,1634,(0)⟩,(4669/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,844697760988774,(343699999/10000000),(343700001/10000000),(844039/12500000)⟩)) (.split (.leaf ⟨⟨2380000000000000,4,1648,(0)⟩,(4667/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,879170530573302,(172049999/5000000),(344100001/10000000),(1689799/25000000)⟩) (.leaf ⟨⟨2490000000000000,4,1663,(0)⟩,(4665/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,915050160573137,(344499999/10000000),(344500001/10000000),(3383037/50000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨2190000000000000,4,1620,(0)⟩,(1163/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,811576688033628,(343299999/10000000),(343300001/10000000),(6354417/100000000)⟩) (.leaf ⟨⟨2290000000000000,4,1634,(0)⟩,(2325/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,844697760988774,(343699999/10000000),(343700001/10000000),(3180503/50000000)⟩)) (.split (.leaf ⟨⟨2380000000000000,4,1648,(0)⟩,(581/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,879170530573302,(172049999/5000000),(344100001/10000000),(6367591/100000000)⟩) (.leaf ⟨⟨2490000000000000,4,1663,(0)⟩,(4645/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,915050160573137,(344499999/10000000),(344500001/10000000),(6374169/100000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel354

namespace ClosedCusp.Panel209Panel360
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (528870666666666666666667/1664000000000000000000000) (31926646666666666666666687/99840000000000000000000000) 1902257421010000000 5095443000000 6107781407000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1970000000000000,4,1620,(0)⟩,(9/128),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1001224353999446,(345399999/10000000),(345400001/10000000),(4498447/100000000)⟩) (.leaf ⟨⟨2060000000000000,4,1634,(0)⟩,(4605/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1042085095026437,(345799999/10000000),(345800001/10000000),(563167/12500000)⟩)) (.split (.leaf ⟨⟨2140000000000000,4,1648,(0)⟩,(4603/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1084613394528813,(346199999/10000000),(346200001/10000000),(4512219/100000000)⟩) (.leaf ⟨⟨2230000000000000,4,1663,(0)⟩,(4601/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1128877306858967,(173299999/5000000),(346600001/10000000),(4519097/100000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1970000000000000,4,1620,(0)⟩,(4589/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1001224353999446,(345399999/10000000),(345400001/10000000),(4154939/100000000)⟩) (.leaf ⟨⟨2060000000000000,4,1634,(0)⟩,(4587/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1042085095026437,(345799999/10000000),(345800001/10000000),(4161549/100000000)⟩)) (.split (.leaf ⟨⟨2140000000000000,4,1648,(0)⟩,(573/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1084613394528813,(346199999/10000000),(346200001/10000000),(521019/12500000)⟩) (.leaf ⟨⟨2230000000000000,4,1663,(0)⟩,(2291/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1128877306858967,(173299999/5000000),(346600001/10000000),(16699/400000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel360

namespace ClosedCusp.Panel209Panel366
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (31926646666666666666666687/99840000000000000000000000) (16060526666666666666666677/49920000000000000000000000) 1900422682489000000 5002928000000 6070702763000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1770000000000000,4,1620,(0)⟩,(4549/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1235188518623482,(347499999/10000000),(347500001/10000000),(2546963/100000000)⟩) (.leaf ⟨⟨1850000000000000,4,1634,(0)⟩,(4547/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1285597518342054,(347899999/10000000),(347900001/10000000),(319217/12500000)⟩)) (.split (.leaf ⟨⟨1930000000000000,4,1648,(0)⟩,(4545/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1338063748365405,(348299999/10000000),(348300001/10000000),(5121/200000)⟩) (.leaf ⟨⟨2010000000000000,4,1663,(0)⟩,(2271/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1392671165854965,(348699999/10000000),(348700001/10000000),(1283629/50000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1770000000000000,4,1620,(0)⟩,(4531/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1235188518623482,(347499999/10000000),(347500001/10000000),(2250801/100000000)⟩) (.leaf ⟨⟨1850000000000000,4,1634,(0)⟩,(4529/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1285597518342054,(347899999/10000000),(347900001/10000000),(1128657/50000000)⟩)) (.split (.leaf ⟨⟨1930000000000000,4,1648,(0)⟩,(2263/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1338063748365405,(348299999/10000000),(348300001/10000000),(113191/5000000)⟩) (.leaf ⟨⟨2010000000000000,4,1663,(0)⟩,(1131/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1392671165854965,(348699999/10000000),(348700001/10000000),(2270319/100000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel366

namespace ClosedCusp.Panel209Panel372
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (16060526666666666666666677/49920000000000000000000000) (10771820000000000000000007/33280000000000000000000000) 1898751897051000000 4912639000000 6034071592000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1590000000000000,4,1620,(0)⟩,(4495/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1523824975336262,(349599999/10000000),(349600001/10000000),(888251/100000000)⟩) (.leaf ⟨⟨1660000000000000,4,1634,(0)⟩,(4493/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1586013452313430,(349999999/10000000),(350000001/10000000),(447397/50000000)⟩)) (.split (.leaf ⟨⟨1730000000000000,4,1648,(0)⟩,(4491/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1650739889181882,(350399999/10000000),(350400001/10000000),(56333/6250000)⟩) (.leaf ⟨⟨1810000000000000,4,1663,(0)⟩,(561/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1735375133131881,(350899999/10000000),(175450001/5000000),(17201/2000000)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1590000000000000,4,1620,(0)⟩,(4477/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1523824975336262,(349599999/10000000),(349600001/10000000),(159821/25000000)⟩) (.leaf ⟨⟨1660000000000000,4,1634,(0)⟩,(4475/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1586013452313430,(349999999/10000000),(350000001/10000000),(645589/100000000)⟩)) (.split (.leaf ⟨⟨1730000000000000,4,1648,(0)⟩,(4473/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1650739889181882,(350399999/10000000),(350400001/10000000),(130377/20000000)⟩) (.leaf ⟨⟨1810000000000000,4,1663,(0)⟩,(2235/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,1735375133131881,(350899999/10000000),(175450001/5000000),(152971/25000000)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel372

namespace ClosedCusp.Panel209Panel378
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (10771820000000000000000007/33280000000000000000000000) (507966666666666666666667/1560000000000000000000000) 1897603553097000000 4824509000000 5997879843000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1430000000000000,4,1620,(0)⟩,(4453/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1490000000000000,4,1634,(0)⟩,(4451/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1560000000000000,4,1648,(0)⟩,(4449/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1620000000000000,4,1663,(0)⟩,(2223/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1430000000000000,4,1620,(0)⟩,(4439/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1490000000000000,4,1634,(0)⟩,(4437/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1560000000000000,4,1648,(0)⟩,(4435/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1620000000000000,4,1663,(0)⟩,(277/4096),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel378

namespace ClosedCusp.Panel209Panel384
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (507966666666666666666667/1560000000000000000000000) (503142666666666666666667/1536000000000000000000000) 1896997064087000000 4738475000000 5962119655000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1290000000000000,4,1620,(0)⟩,(4425/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1340000000000000,4,1634,(0)⟩,(4423/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1400000000000000,4,1648,(0)⟩,(4421/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1460000000000000,4,1663,(0)⟩,(2209/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1290000000000000,4,1620,(0)⟩,(1103/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1340000000000000,4,1634,(0)⟩,(2205/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1400000000000000,4,1648,(0)⟩,(4407/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1460000000000000,4,1663,(0)⟩,(4405/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel384

namespace ClosedCusp.Panel209Panel390
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (503142666666666666666667/1536000000000000000000000) (5483113333333333333333337/16640000000000000000000000) 1896398848819000000 4654475000000 5926783356000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1160000000000000,4,1620,(0)⟩,(2199/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1210000000000000,4,1634,(0)⟩,(1099/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1260000000000000,4,1648,(0)⟩,(4393/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1310000000000000,4,1663,(0)⟩,(4391/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1160000000000000,4,1620,(0)⟩,(137/2048),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1210000000000000,4,1634,(0)⟩,(4381/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1260000000000000,4,1648,(0)⟩,(4379/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1310000000000000,4,1663,(0)⟩,(4377/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel390

namespace ClosedCusp.Panel209Panel396
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (5483113333333333333333337/16640000000000000000000000) (33093086666666666666666689/99840000000000000000000000) 1895795031197000000 4572448000000 5891863452000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1040000000000000,4,1620,(0)⟩,(2185/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1090000000000000,4,1634,(0)⟩,(273/4096),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1130000000000000,4,1648,(0)⟩,(4365/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1180000000000000,4,1663,(0)⟩,(4363/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨1040000000000000,4,1620,(0)⟩,(1089/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1090000000000000,4,1634,(0)⟩,(2177/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1130000000000000,4,1648,(0)⟩,(4351/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1180000000000000,4,1663,(0)⟩,(4349/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel396

namespace ClosedCusp.Panel209Panel402
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (33093086666666666666666689/99840000000000000000000000) (8321873333333333333333339/24960000000000000000000000) 1895186135833000000 4492337000000 5857352627000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨942000000000000,4,1620,(0)⟩,(4341/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨981000000000000,4,1634,(0)⟩,(4339/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1020000000000000,4,1648,(0)⟩,(4337/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1060000000000000,4,1663,(0)⟩,(2167/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨942000000000000,4,1620,(0)⟩,(541/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨981000000000000,4,1634,(0)⟩,(4325/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨1020000000000000,4,1648,(0)⟩,(4323/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨1060000000000000,4,1663,(0)⟩,(4321/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel402

namespace ClosedCusp.Panel209Panel408
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (8321873333333333333333339/24960000000000000000000000) (11160633333333333333333341/33280000000000000000000000) 1894584996586000000 4414087000000 5823243735000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨847000000000000,4,1620,(0)⟩,(4313/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨882000000000000,4,1634,(0)⟩,(4311/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨919000000000000,4,1648,(0)⟩,(4309/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨957000000000000,4,1663,(0)⟩,(2153/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨847000000000000,4,1620,(0)⟩,(4299/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨882000000000000,4,1634,(0)⟩,(537/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨919000000000000,4,1648,(0)⟩,(2147/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨957000000000000,4,1663,(0)⟩,(1073/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel408

namespace ClosedCusp.Panel209Panel414
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (11160633333333333333333341/33280000000000000000000000) (3367630666666666666666669/9984000000000000000000000) 1893985431049000000 4337644000000 5789529794000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨762000000000000,4,1620,(0)⟩,(4285/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨794000000000000,4,1634,(0)⟩,(2141/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨826000000000000,4,1648,(0)⟩,(535/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨861000000000000,4,1663,(0)⟩,(2139/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨762000000000000,4,1620,(0)⟩,(2135/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨794000000000000,4,1634,(0)⟩,(4267/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨826000000000000,4,1648,(0)⟩,(4265/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨861000000000000,4,1663,(0)⟩,(4263/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel414

namespace ClosedCusp.Panel209Panel420
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (3367630666666666666666669/9984000000000000000000000) (33870713333333333333333357/99840000000000000000000000) 1893374602888000000 4262956000000 5756203984000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨685000000000000,4,1620,(0)⟩,(4255/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨714000000000000,4,1634,(0)⟩,(4253/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨743000000000000,4,1648,(0)⟩,(4251/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨774000000000000,4,1663,(0)⟩,(531/8192),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨685000000000000,4,1620,(0)⟩,(4241/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨714000000000000,4,1634,(0)⟩,(2119/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨743000000000000,4,1648,(0)⟩,(1059/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨774000000000000,4,1663,(0)⟩,(2117/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel420

namespace ClosedCusp.Panel209Panel426
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (33870713333333333333333357/99840000000000000000000000) (1419380000000000000000001/4160000000000000000000000) 1892771768249000000 4189972000000 5723259640000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨617000000000000,4,1620,(0)⟩,(2113/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨642000000000000,4,1634,(0)⟩,(4223/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨668000000000000,4,1648,(0)⟩,(4221/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨696000000000000,4,1663,(0)⟩,(4219/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨617000000000000,4,1620,(0)⟩,(4211/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨642000000000000,4,1634,(0)⟩,(4209/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨668000000000000,4,1648,(0)⟩,(4207/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨696000000000000,4,1663,(0)⟩,(1051/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel426

namespace ClosedCusp.Panel209Panel432
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (1419380000000000000000001/4160000000000000000000000) (34259526666666666666666691/99840000000000000000000000) 1892164302647000000 4118645000000 5690690251000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨555000000000000,4,1620,(0)⟩,(1049/16384),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨577000000000000,4,1634,(0)⟩,(4193/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨601000000000000,4,1648,(0)⟩,(4191/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨626000000000000,4,1663,(0)⟩,(4189/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨555000000000000,4,1620,(0)⟩,(4181/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨577000000000000,4,1634,(0)⟩,(4179/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨601000000000000,4,1648,(0)⟩,(4177/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨626000000000000,4,1663,(0)⟩,(2087/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel432

namespace ClosedCusp.Panel209Panel438
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (34259526666666666666666691/99840000000000000000000000) (17226966666666666666666679/49920000000000000000000000) 1891552479042000000 4048928000000 5658489451000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨499000000000000,4,1620,(0)⟩,(2083/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨519000000000000,4,1634,(0)⟩,(4163/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨541000000000000,4,1648,(0)⟩,(4161/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨563000000000000,4,1663,(0)⟩,(2079/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨499000000000000,4,1620,(0)⟩,(4151/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨519000000000000,4,1634,(0)⟩,(4149/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨541000000000000,4,1648,(0)⟩,(2073/32768),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨563000000000000,4,1663,(0)⟩,(259/4096),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel438

namespace ClosedCusp.Panel209Panel444
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (17226966666666666666666679/49920000000000000000000000) (461977866666666666666667/1331200000000000000000000) 1890948753599000000 3980776000000 5626651018000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨449000000000000,4,1620,(0)⟩,(4135/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨467000000000000,4,1634,(0)⟩,(4133/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨486000000000000,4,1648,(0)⟩,(2065/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨506000000000000,4,1663,(0)⟩,(129/2048),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨449000000000000,4,1620,(0)⟩,(515/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨467000000000000,4,1634,(0)⟩,(2059/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨486000000000000,4,1648,(0)⟩,(1029/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨506000000000000,4,1663,(0)⟩,(4113/65536),⟨4294967296,1619,0,0,0,(262488659/20000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel444

namespace ClosedCusp.Panel209Panel450
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (461977866666666666666667/1331200000000000000000000) (8710686666666666666666673/24960000000000000000000000) 1890332830732000000 3914145000000 5595168870000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨404000000000000,4,1620,(0)⟩,(4105/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨420000000000000,4,1634,(0)⟩,(2051/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨437000000000000,4,1648,(0)⟩,(1025/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨455000000000000,4,1663,(0)⟩,(4097/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨404000000000000,4,1620,(0)⟩,(4089/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨420000000000000,4,1634,(0)⟩,(4087/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨437000000000000,4,1648,(0)⟩,(4085/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨455000000000000,4,1663,(0)⟩,(2041/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel450

namespace ClosedCusp.Panel209Panel456
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (8710686666666666666666673/24960000000000000000000000) (35037153333333333333333359/99840000000000000000000000) 1889717015033000000 3848992000000 5564037059000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨363000000000000,4,1620,(0)⟩,(4073/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨378000000000000,4,1634,(0)⟩,(4071/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨393000000000000,4,1648,(0)⟩,(1017/16384),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨409000000000000,4,1663,(0)⟩,(2033/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨363000000000000,4,1620,(0)⟩,(2029/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨378000000000000,4,1634,(0)⟩,(507/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨393000000000000,4,1648,(0)⟩,(4053/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨409000000000000,4,1663,(0)⟩,(4051/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel456

namespace ClosedCusp.Panel209Panel462
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (35037153333333333333333359/99840000000000000000000000) (451686666666666666666667/1280000000000000000000000) 1889096589134000000 3785278000000 5533249771000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨327000000000000,4,1620,(0)⟩,(2021/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨340000000000000,4,1634,(0)⟩,(4039/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨353000000000000,4,1648,(0)⟩,(4037/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨368000000000000,4,1663,(0)⟩,(2017/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨327000000000000,4,1620,(0)⟩,(4027/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨340000000000000,4,1634,(0)⟩,(503/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨353000000000000,4,1648,(0)⟩,(2011/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨368000000000000,4,1663,(0)⟩,(4019/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel462

namespace ClosedCusp.Panel209Panel468
open LegendreP2.Skeleton LegendreP2.Proofs G28 H25
set_option maxHeartbeats 0
set_option maxRecDepth 330000
set_option Elab.async false
def entry := priorityStep (451686666666666666666667/1280000000000000000000000) (35425966666666666666666693/99840000000000000000000000) 1888483377230000000 3722962000000 5502801317000000
private def w0 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨294000000000000,4,1620,(0)⟩,(2005/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨306000000000000,4,1634,(0)⟩,(501/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨318000000000000,4,1648,(0)⟩,(4005/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨331000000000000,4,1663,(0)⟩,(4003/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
private def w1 : MovingMix.Tree := (.split (.split (.leaf ⟨⟨294000000000000,4,1620,(0)⟩,(1997/32768),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨306000000000000,4,1634,(0)⟩,(499/8192),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)) (.split (.leaf ⟨⟨318000000000000,4,1648,(0)⟩,(3989/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩) (.leaf ⟨⟨331000000000000,4,1663,(0)⟩,(3987/65536),⟨1073741824,1619,0,0,0,(653632119/50000000)⟩,0,0,(0),(0),(0)⟩)))
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob Panel209.row Panel209.job entry := by
  apply Height226.join_halves
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w0 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact IndependentCutTree.treeJob (BucketOracle.test Panel209Oracle.bank) (BucketOracle.proves Panel209Oracle.sound pe) pe w1 _ _ _ 210 rfl rfl Panel209.geometry Panel209.degree (by decide +kernel) (by decide +kernel) (by decide +kernel)
end ClosedCusp.Panel209Panel468
