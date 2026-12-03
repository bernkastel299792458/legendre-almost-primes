import S8.RealRows.ActualS8Row258
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle258

namespace ClosedCusp.Dyadic258PriceJ6K24End25D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(39/160),(391/1600),(2127534518939/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨670000000000000000000,6,4096,(-1/2)⟩,(419/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,159011874857757,(326999999/10000000),(327000001/10000000),(191415291/50000000)⟩) (.leaf ⟨⟨928000000000000000000,6,4334,(-1/2)⟩,(209/2048),⟨1125899906842624,4328,0,0,0,(11663397742549/781250000000)⟩,0,198140997147323,(329199999/10000000),(329200001/10000000),(385078049/100000000)⟩)) (.split (.leaf ⟨⟨1280000000000000000000,6,4585,(-1/2)⟩,(417/4096),⟨2251799813685248,4584,0,0,0,(1502821780022101/100000000000000)⟩,0,246898885920660,(331399999/10000000),(331400001/10000000),(387325487/100000000)⟩) (.leaf ⟨⟨1780000000000000000000,6,4852,(-1/2)⟩,(13/128),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,307654956553682,(333599999/10000000),(333600001/10000000),(194786449/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K24End25D3

namespace ClosedCusp.Dyadic258PriceJ6K30End31D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(393/1600),(197/800),(2115746695977/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨758000000000000000000,6,4096,(-1/4)⟩,(211/2048),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,204175288872530,(329499999/10000000),(329500001/10000000),(9375173/2500000)⟩) (.leaf ⟨⟨1050000000000000000000,6,4334,(-1/4)⟩,(421/4096),⟨1125899906842624,4328,0,0,0,(11663397742549/781250000000)⟩,0,254418076425016,(331699999/10000000),(331700001/10000000),(377222743/100000000)⟩)) (.split (.leaf ⟨⟨1450000000000000000000,6,4585,(-1/4)⟩,(105/1024),⟨1125899906842624,4584,0,0,0,(1502562916713227/100000000000000)⟩,0,320210593514763,(333999999/10000000),(334000001/10000000),(189461711/50000000)⟩) (.leaf ⟨⟨2010000000000000000000,6,4852,(-1/4)⟩,(419/4096),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,399006969466321,(336199999/10000000),(336200001/10000000),(381139361/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K30End31D3

namespace ClosedCusp.Dyadic258PriceJ6K32End33D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(197/800),(79/320),(2111976338323/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨727000000000000000000,6,4096,(-1/4)⟩,(417/4096),⟨1125899906842624,4094,0,0,0,(1483462784508649/100000000000000)⟩,0,221180449974410,(165149999/5000000),(330300001/10000000),(369150049/100000000)⟩) (.leaf ⟨⟨784000000000000000000,6,4334,(-1/2)⟩,(99/1024),⟨1125899906842624,4328,0,0,0,(11663397742549/781250000000)⟩,0,278377716533999,(332599999/10000000),(332600001/10000000),(72118517/20000000)⟩)) (.split (.leaf ⟨⟨1390000000000000000000,6,4585,(-1/4)⟩,(415/4096),⟨1125899906842624,4584,0,0,0,(1502562916713227/100000000000000)⟩,0,346879994887065,(167399999/5000000),(334800001/10000000),(46631581/12500000)⟩) (.leaf ⟨⟨1920000000000000000000,6,4852,(-1/4)⟩,(207/2048),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,432239089935044,(336999999/10000000),(337000001/10000000),(375259111/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job6 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ6K32End33D3

namespace ClosedCusp.Dyadic258PriceJ7K4End5D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(149/600),(299/1200),(1049992599969/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨623000000000000000000,6,4096,(-1/4)⟩,(399/4096),⟨562949953421312,4094,0,0,0,(741594513625713/50000000000000)⟩,0,292650447267352,(333099999/10000000),(333100001/10000000),(349353723/100000000)⟩) (.leaf ⟨⟨862000000000000000000,6,4334,(-1/4)⟩,(199/2048),⟨1125899906842624,4328,0,0,0,(11663397742549/781250000000)⟩,0,368329855836554,(335399999/10000000),(335400001/10000000),(175517141/50000000)⟩)) (.split (.leaf ⟨⟨1190000000000000000000,6,4585,(-1/4)⟩,(397/4096),⟨1125899906842624,4584,0,0,0,(1502562916713227/100000000000000)⟩,0,458967262538535,(337599999/10000000),(337600001/10000000),(70641657/20000000)⟩) (.leaf ⟨⟨1640000000000000000000,6,4852,(-1/4)⟩,(99/1024),⟨2251799813685248,4832,0,0,0,(189042400775393/12500000000000)⟩,0,577656201188307,(339899999/10000000),(339900001/10000000),(354889363/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle258.bank) cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle258.bank) (BucketOracle.proves DyadicOracle258.sound pe) pe cert _ _ _ 265 rfl rfl (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic258PriceJ7K4End5D3
