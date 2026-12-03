import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ16K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(187/800),(28136675833333333333333381847/120311360000000000000000208000),(274172936047/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨298000000000000000000,6,3165,(-1/2)⟩,(513/4096),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,15626667095943,(151899999/5000000),(303800001/10000000),(469950577/100000000)⟩) (.leaf ⟨⟨280000000000000000000,6,3269,(-3/4)⟩,(123/1024),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,17619017951355,(152499999/5000000),(305000001/10000000),(91965277/20000000)⟩)) (.split (.leaf ⟨⟨339000000000000000000,6,3376,(-3/4)⟩,(123/1024),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,20065037729309,(153149999/5000000),(306300001/10000000),(92185931/20000000)⟩) (.leaf ⟨⟨410000000000000000000,6,3486,(-3/4)⟩,(491/4096),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,22623266866618,(153749999/5000000),(307500001/10000000),(18505301/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job16 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ16K4End4D2

namespace ClosedCusp.Dyadic250PriceJ17K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(28136675833333333333333381847/120311360000000000000000208000),(47/200),(2195644642599/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨277000000000000000000,6,3165,(-1/2)⟩,(1/8),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,15942346711433,(151999999/5000000),(304000001/10000000),(468377069/100000000)⟩) (.leaf ⟨⟨334000000000000000000,6,3269,(-1/2)⟩,(511/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,17974945723928,(152599999/5000000),(305200001/10000000),(117519277/25000000)⟩)) (.split (.leaf ⟨⟨315000000000000000000,6,3376,(-3/4)⟩,(491/4096),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,20266694711039,(153199999/5000000),(306400001/10000000),(459973823/100000000)⟩) (.leaf ⟨⟨380000000000000000000,6,3486,(-3/4)⟩,(245/2048),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,22850634478617,(153799999/5000000),(307600001/10000000),(28854713/6250000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job17 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ17K0End3D2

namespace ClosedCusp.Dyadic250PriceJ17K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(47/200),(150935955833333333333333593559/641660586666666666666667776000),(2184544813053/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨212000000000000000000,6,3165,(-3/4)⟩,(481/4096),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,18338063714460,(305399999/10000000),(305400001/10000000),(222401691/50000000)⟩) (.leaf ⟨⟨257000000000000000000,6,3269,(-3/4)⟩,(15/128),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,20883907453242,(153349999/5000000),(306700001/10000000),(445904079/100000000)⟩)) (.split (.leaf ⟨⟨398000000000000000000,6,3376,(-1/2)⟩,(125/1024),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,23546539902205,(153949999/5000000),(307900001/10000000),(18369401/4000000)⟩) (.leaf ⟨⟨481000000000000000000,6,3486,(-1/2)⟩,(125/1024),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,26548649605325,(154549999/5000000),(309100001/10000000),(460923059/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job17 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ17K4End4D2

namespace ClosedCusp.Dyadic250PriceJ18K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(150935955833333333333333593559/641660586666666666666667776000),(189/800),(546235451987/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨255000000000000000000,6,3165,(-1/2)⟩,(499/4096),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,18896540898493,(152849999/5000000),(305700001/10000000),(45397381/10000000)⟩) (.leaf ⟨⟨240000000000000000000,6,3269,(-3/4)⟩,(239/2048),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,21519917121859,(153499999/5000000),(307000001/10000000),(443454193/100000000)⟩)) (.split (.leaf ⟨⟨372000000000000000000,6,3376,(-1/2)⟩,(249/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,24263638801145,(154099999/5000000),(308200001/10000000),(228375181/50000000)⟩) (.leaf ⟨⟨450000000000000000000,6,3486,(-1/2)⟩,(249/2048),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,27357176356150,(154699999/5000000),(309400001/10000000),(114608989/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job18 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ18K0End3D2

namespace ClosedCusp.Dyadic250PriceJ18K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(189/800),(227714460833333333333333725901/962490880000000000000001664000),(2175136182739/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨250000000000000000000,6,3165,(-1/2)⟩,(245/2048),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,21736195884571,(153549999/5000000),(307100001/10000000),(442610017/100000000)⟩) (.leaf ⟨⟨301000000000000000000,6,3269,(-1/2)⟩,(489/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,24507492425166,(154149999/5000000),(308300001/10000000),(444284501/100000000)⟩)) (.split (.leaf ⟨⟨364000000000000000000,6,3376,(-1/2)⟩,(489/4096),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,27632120549481,(309499999/10000000),(309500001/10000000),(17838357/4000000)⟩) (.leaf ⟨⟨440000000000000000000,6,3486,(-1/2)⟩,(61/512),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,31468243173196,(155399999/5000000),(310800001/10000000),(2235241/500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job18 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ18K4End4D2

namespace ClosedCusp.Dyadic250PriceJ19K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227714460833333333333333725901/962490880000000000000001664000),(19/80),(543612417289/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨235000000000000000000,6,3165,(-1/2)⟩,(243/2048),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,22623266866618,(153749999/5000000),(307500001/10000000),(439255687/100000000)⟩) (.leaf ⟨⟨284000000000000000000,6,3269,(-1/2)⟩,(243/2048),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,25507662164552,(308699999/10000000),(308700001/10000000),(3527411/800000)⟩)) (.split (.leaf ⟨⟨343000000000000000000,6,3376,(-1/2)⟩,(485/4096),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,29048849665247,(154999999/5000000),(310000001/10000000),(8840293/2000000)⟩) (.leaf ⟨⟨414000000000000000000,6,3486,(-1/2)⟩,(485/4096),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,32752486539569,(311199999/10000000),(311200001/10000000),(110921317/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job19 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ19K0End3D2

namespace ClosedCusp.Dyadic250PriceJ19K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(19/80),(458049975833333333333334122927/1924981760000000000000003328000),(2165836474577/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨228000000000000000000,6,3165,(-1/2)⟩,(119/1024),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,25507662164552,(308699999/10000000),(308700001/10000000),(53699239/12500000)⟩) (.leaf ⟨⟨276000000000000000000,6,3269,(-1/2)⟩,(475/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,28759808781682,(154949999/5000000),(309900001/10000000),(215627151/50000000)⟩)) (.split (.leaf ⟨⟨333000000000000000000,6,3376,(-1/2)⟩,(237/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,32752486539569,(311199999/10000000),(311200001/10000000),(216170171/50000000)⟩) (.leaf ⟨⟨402000000000000000000,6,3486,(-1/2)⟩,(237/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,36928325454759,(156199999/5000000),(312400001/10000000),(434000633/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job19 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ19K4End5D2

namespace ClosedCusp.Dyadic250PriceJ20K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(458049975833333333333334122927/1924981760000000000000003328000),(287/1200),(541221718783/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨211000000000000000000,6,3165,(-1/2)⟩,(471/4096),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,27084967903253,(154649999/5000000),(309300001/10000000),(424826859/100000000)⟩) (.leaf ⟨⟨255000000000000000000,6,3269,(-1/2)⟩,(471/4096),⟨562949953421312,3260,0,0,0,(90151769397199/6250000000000)⟩,0,30538216036046,(155249999/5000000),(310500001/10000000),(53310257/12500000)⟩)) (.split (.leaf ⟨⟨307000000000000000000,6,3376,(-1/2)⟩,(235/2048),⟨562949953421312,3374,0,0,0,(362222587851783/25000000000000)⟩,0,34777787197949,(155899999/5000000),(311800001/10000000),(106891731/25000000)⟩) (.leaf ⟨⟨371000000000000000000,6,3486,(-1/2)⟩,(235/2048),⟨562949953421312,3470,0,0,0,(726749472838087/50000000000000)⟩,0,39211845570585,(156499999/5000000),(313000001/10000000),(429222009/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job20 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ20K0End3D2
