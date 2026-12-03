import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ20K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(287/1200),(12796417500000000000000022057/53471715555555555555555648000),(2153039395949/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨209000000000000000000,6,3165,(-1/2)⟩,(115/1024),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,31784504274932,(155449999/5000000),(310900001/10000000),(206112021/50000000)⟩) (.leaf ⟨⟨252000000000000000000,6,3269,(-1/2)⟩,(115/1024),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,35836928498997,(156049999/5000000),(312100001/10000000),(206932461/50000000)⟩)) (.split (.leaf ⟨⟨305000000000000000000,6,3376,(-1/2)⟩,(459/4096),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,40812111345833,(156699999/5000000),(313400001/10000000),(207473059/50000000)⟩) (.leaf ⟨⟨368000000000000000000,6,3486,(-1/2)⟩,(459/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,46015527048734,(314599999/10000000),(314600001/10000000),(416586851/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job20 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ20K4End4D2

namespace ClosedCusp.Dyadic250PriceJ21K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(12796417500000000000000022057/53471715555555555555555648000),(577/2400),(1077512864817/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨194000000000000000000,6,3165,(-1/2)⟩,(459/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,32426593853372,(155549999/5000000),(311100001/10000000),(410684297/100000000)⟩) (.leaf ⟨⟨235000000000000000000,6,3269,(-1/2)⟩,(459/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,36560882477120,(156149999/5000000),(312300001/10000000),(412323437/100000000)⟩)) (.split (.leaf ⟨⟨283000000000000000000,6,3376,(-1/2)⟩,(229/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,41222279883916,(156749999/5000000),(313500001/10000000),(413962517/100000000)⟩) (.leaf ⟨⟨342000000000000000000,6,3486,(-1/2)⟩,(229/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,46945102357155,(157399999/5000000),(314800001/10000000),(207521597/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job21 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ21K0End3D2

namespace ClosedCusp.Dyadic250PriceJ21K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(577/2400),(463292084166666666666667465177/1924981760000000000000003328000),(536252376789/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨191000000000000000000,6,3165,(-1/2)⟩,(225/2048),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,37299461295718,(156249999/5000000),(312500001/10000000),(199874849/50000000)⟩) (.leaf ⟨⟨231000000000000000000,6,3269,(-1/2)⟩,(449/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,42055025176529,(156849999/5000000),(313700001/10000000),(200687721/50000000)⟩)) (.split (.leaf ⟨⟨278000000000000000000,6,3376,(-1/2)⟩,(7/64),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,47893456332463,(157499999/5000000),(315000001/10000000),(80490421/20000000)⟩) (.leaf ⟨⟨336000000000000000000,6,3486,(-1/2)⟩,(7/64),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,53999721226107,(316199999/10000000),(316200001/10000000),(5050971/1250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job21 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ21K4End5D2

namespace ClosedCusp.Dyadic250PriceJ22K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(463292084166666666666667465177/1924981760000000000000003328000),(387/1600),(536522665401/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨177000000000000000000,6,3165,(-1/2)⟩,(447/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,38435399006197,(156399999/5000000),(312800001/10000000),(198685961/50000000)⟩) (.leaf ⟨⟨213000000000000000000,6,3269,(-1/2)⟩,(447/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,43771323312664,(157049999/5000000),(314100001/10000000),(199223789/50000000)⟩)) (.split (.leaf ⟨⟨257000000000000000000,6,3376,(-1/2)⟩,(223/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,49352029224492,(315299999/10000000),(315300001/10000000),(400070057/100000000)⟩) (.leaf ⟨⟨310000000000000000000,6,3486,(-1/2)⟩,(223/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,56203491655517,(158299999/5000000),(316600001/10000000),(200572963/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job22 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ22K0End3D2

namespace ClosedCusp.Dyadic250PriceJ22K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(387/1600),(232956569166666666666667068151/962490880000000000000001664000),(2134990951011/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨175000000000000000000,6,3165,(-1/2)⟩,(437/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,45104358564680,(157199999/5000000),(314400001/10000000),(192651169/50000000)⟩) (.leaf ⟨⟨211000000000000000000,6,3269,(-1/2)⟩,(109/1024),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,50855022274184,(157799999/5000000),(315600001/10000000),(38690987/10000000)⟩)) (.split (.leaf ⟨⟨255000000000000000000,6,3376,(-1/2)⟩,(109/1024),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,57915142800446,(158449999/5000000),(316900001/10000000),(387980721/100000000)⟩) (.leaf ⟨⟨307000000000000000000,6,3486,(-1/2)⟩,(435/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,65955408445447,(159099999/5000000),(318200001/10000000),(389051837/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job22 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ22K4End4D2

namespace ClosedCusp.Dyadic250PriceJ23K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(232956569166666666666667068151/962490880000000000000001664000),(389/1600),(2136663972909/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨163000000000000000000,6,3165,(-1/2)⟩,(435/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,46015527048734,(314599999/10000000),(314600001/10000000),(383781321/100000000)⟩) (.leaf ⟨⟨197000000000000000000,6,3269,(-1/2)⟩,(435/4096),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,52403788276740,(157949999/5000000),(315900001/10000000),(192425799/50000000)⟩)) (.split (.leaf ⟨⟨237000000000000000000,6,3376,(-1/2)⟩,(217/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,59085106292856,(158549999/5000000),(317100001/10000000),(386456967/100000000)⟩) (.leaf ⟨⟨286000000000000000000,6,3486,(-1/2)⟩,(217/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,67287796078057,(159199999/5000000),(318400001/10000000),(387527361/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job23 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ23K0End3D2

namespace ClosedCusp.Dyadic250PriceJ23K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(389/1600),(156178064166666666666666935809/641660586666666666666667776000),(2126694516051/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨160000000000000000000,6,3165,(-1/2)⟩,(423/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,52930455104764,(157999999/5000000),(316000001/10000000),(373317673/100000000)⟩) (.leaf ⟨⟨193000000000000000000,6,3269,(-1/2)⟩,(211/2048),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,60278704615595,(158649999/5000000),(317300001/10000000),(187191509/50000000)⟩)) (.split (.leaf ⟨⟨233000000000000000000,6,3376,(-1/2)⟩,(211/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,67964049671367,(159249999/5000000),(318500001/10000000),(93993593/25000000)⟩) (.leaf ⟨⟨281000000000000000000,6,3486,(-1/2)⟩,(211/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,77399388811437,(159899999/5000000),(319800001/10000000),(377039781/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job23 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ23K4End5D2

namespace ClosedCusp.Dyadic250PriceJ24K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(156178064166666666666666935809/641660586666666666666667776000),(587/2400),(531920607869/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨148000000000000000000,6,3165,(-1/2)⟩,(421/4096),⟨281474976710656,3164,0,0,0,(1435961401530881/100000000000000)⟩,0,55090587955945,(158199999/5000000),(316400001/10000000),(92617109/25000000)⟩) (.leaf ⟨⟨179000000000000000000,6,3269,(-1/2)⟩,(105/1024),⟨281474976710656,3260,0,0,0,(1442173385169961/100000000000000)⟩,0,62114464471985,(158799999/5000000),(317600001/10000000),(186028171/50000000)⟩)) (.split (.leaf ⟨⟨215000000000000000000,6,3376,(-1/2)⟩,(105/1024),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,70737715155705,(159449999/5000000),(318900001/10000000),(93280107/25000000)⟩) (.leaf ⟨⟨260000000000000000000,6,3486,(-1/2)⟩,(419/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,80558117790850,(160099999/5000000),(320200001/10000000),(93546179/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job24 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ24K0End3D2
