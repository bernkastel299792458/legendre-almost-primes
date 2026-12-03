import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ10K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(211988135833333333333333699151/962490880000000000000001664000),(177/800),(462848604701/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨194000000000000000000,6,3165,(-7/4)⟩,(553/4096),⟨2251799813685248,3164,0,0,0,(71828149478763/5000000000000)⟩,0,2715507564249,(143149999/5000000),(286300001/10000000),(35331629/6250000)⟩) (.leaf ⟨⟨183000000000000000000,6,3269,(-2)⟩,(133/1024),⟨4503599627370496,3260,0,0,0,(360734675599581/25000000000000)⟩,0,3031261544136,(143699999/5000000),(287400001/10000000),(110940309/20000000)⟩)) (.split (.leaf ⟨⟨222000000000000000000,6,3376,(-2)⟩,(133/1024),⟨4503599627370496,3374,0,0,0,(1449425747156419/100000000000000)⟩,0,3417737847327,(144299999/5000000),(288600001/10000000),(556547637/100000000)⟩) (.leaf ⟨⟨269000000000000000000,6,3486,(-2)⟩,(133/1024),⟨4503599627370496,3470,0,0,0,(1454052596403373/100000000000000)⟩,0,3815145809549,(144849999/5000000),(289700001/10000000),(559079649/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job10 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ10K0End3D2

namespace ClosedCusp.Dyadic250PriceJ10K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(2305921394373/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨179000000000000000000,6,3165,(-7/4)⟩,(271/2048),⟨2251799813685248,3164,0,0,0,(71828149478763/5000000000000)⟩,0,3092497089300,(287599999/10000000),(287600001/10000000),(276455601/50000000)⟩) (.leaf ⟨⟨168000000000000000000,6,3269,(-2)⟩,(521/4096),⟨4503599627370496,3260,0,0,0,(360734675599581/25000000000000)⟩,0,3452086683743,(144349999/5000000),(288700001/10000000),(271218901/50000000)⟩)) (.split (.leaf ⟨⟨262000000000000000000,6,3376,(-7/4)⟩,(271/2048),⟨4503599627370496,3374,0,0,0,(1449425747156419/100000000000000)⟩,0,3892216867299,(144949999/5000000),(289900001/10000000),(557262301/100000000)⟩) (.leaf ⟨⟨318000000000000000000,6,3486,(-7/4)⟩,(271/2048),⟨4503599627370496,3470,0,0,0,(1454052596403373/100000000000000)⟩,0,4344796334436,(145499999/5000000),(291000001/10000000),(279890063/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job10 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ10K4End7D2

namespace ClosedCusp.Dyadic250PriceJ10K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(2291034842353/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨222000000000000000000,6,3165,(-3/2)⟩,(137/1024),⟨2251799813685248,3164,0,0,0,(71828149478763/5000000000000)⟩,0,3629078952804,(144599999/5000000),(289200001/10000000),(68845077/12500000)⟩) (.leaf ⟨⟨270000000000000000000,6,3269,(-3/2)⟩,(137/1024),⟨2251799813685248,3260,0,0,0,(57712122461019/4000000000000)⟩,0,4091775093419,(145199999/5000000),(290400001/10000000),(276289463/50000000)⟩)) (.split (.leaf ⟨⟨254000000000000000000,6,3376,(-7/4)⟩,(8433/65536),⟨4503599627370496,3374,0,0,0,(1449425747156419/100000000000000)⟩,0,4567558806034,(145749999/5000000),(291500001/10000000),(542143883/100000000)⟩) (.leaf ⟨⟨396000000000000000000,6,3486,(-3/2)⟩,(8755/65536),⟨4503599627370496,3470,0,0,0,(1454052596403373/100000000000000)⟩,0,5149908173207,(146349999/5000000),(292700001/10000000),(69612047/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job10 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ10K8End9D2

namespace ClosedCusp.Dyadic250PriceJ11K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(1144522440997/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨206000000000000000000,6,3165,(-3/2)⟩,(543/4096),⟨2251799813685248,3164,0,0,0,(71828149478763/5000000000000)⟩,0,3853488662385,(144899999/5000000),(289800001/10000000),(545087669/100000000)⟩) (.leaf ⟨⟨320000000000000000000,6,3269,(-5/4)⟩,(563/4096),⟨2251799813685248,3260,0,0,0,(57712122461019/4000000000000)⟩,0,4344796334436,(145499999/5000000),(291000001/10000000),(139973477/25000000)⟩)) (.split (.leaf ⟨⟨302000000000000000000,6,3376,(-3/2)⟩,(543/4096),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,4850000868742,(146049999/5000000),(292100001/10000000),(549392873/100000000)⟩) (.leaf ⟨⟨366000000000000000000,6,3486,(-3/2)⟩,(543/4096),⟨4503599627370496,3470,0,0,0,(1454052596403373/100000000000000)⟩,0,5468360709663,(146649999/5000000),(293300001/10000000),(551207221/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job11 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ11K0End3D2

namespace ClosedCusp.Dyadic250PriceJ11K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(227829377047/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨244000000000000000000,6,3165,(-5/4)⟩,(551/4096),⟨2251799813685248,3164,0,0,0,(71828149478763/5000000000000)⟩,0,4522110836553,(145699999/5000000),(291400001/10000000),(543173749/100000000)⟩) (.leaf ⟨⟨295000000000000000000,6,3269,(-5/4)⟩,(551/4096),⟨2251799813685248,3260,0,0,0,(57712122461019/4000000000000)⟩,0,5047933159029,(146249999/5000000),(292500001/10000000),(272823533/50000000)⟩)) (.split (.leaf ⟨⟨278000000000000000000,6,3376,(-3/2)⟩,(265/2048),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,5691528743788,(146849999/5000000),(293700001/10000000),(133657671/25000000)⟩) (.leaf ⟨⟨433000000000000000000,6,3486,(-5/4)⟩,(275/2048),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,6417180739295,(147449999/5000000),(294900001/10000000),(549247033/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job11 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ11K4End7D2

namespace ClosedCusp.Dyadic250PriceJ11K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(217230244166666666666667041401/962490880000000000000001664000),(566002944001/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨239000000000000000000,6,3165,(-5/4)⟩,(269/2048),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,5306746226525,(146499999/5000000),(293000001/10000000),(528325727/100000000)⟩) (.leaf ⟨⟨290000000000000000000,6,3269,(-5/4)⟩,(269/2048),⟨2251799813685248,3260,0,0,0,(57712122461019/4000000000000)⟩,0,5983339662538,(147099999/5000000),(294200001/10000000),(530115243/100000000)⟩)) (.split (.leaf ⟨⟨351000000000000000000,6,3376,(-5/4)⟩,(269/2048),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,6679070853398,(147649999/5000000),(295300001/10000000),(532565697/100000000)⟩) (.leaf ⟨⟨425000000000000000000,6,3486,(-5/4)⟩,(269/2048),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,7530631358682,(148249999/5000000),(296500001/10000000),(534355077/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job11 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ11K8End9D2

namespace ClosedCusp.Dyadic250PriceJ12K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(217230244166666666666667041401/962490880000000000000001664000),(363/1600),(566123241103/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨222000000000000000000,6,3165,(-5/4)⟩,(535/4096),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,5523318648472,(146699999/5000000),(293400001/10000000),(65595371/12500000)⟩) (.leaf ⟨⟨268000000000000000000,6,3269,(-5/4)⟩,(535/4096),⟨2251799813685248,3260,0,0,0,(57712122461019/4000000000000)⟩,0,6165559483446,(147249999/5000000),(294500001/10000000),(527208367/100000000)⟩)) (.split (.leaf ⟨⟨325000000000000000000,6,3376,(-5/4)⟩,(535/4096),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,6951648905811,(147849999/5000000),(295700001/10000000),(26449767/5000000)⟩) (.leaf ⟨⟨393000000000000000000,6,3486,(-5/4)⟩,(535/4096),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,7837962254587,(148449999/5000000),(296900001/10000000),(530782371/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job12 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ12K0End3D2

namespace ClosedCusp.Dyadic250PriceJ12K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(363/1600),(73/320),(563471794069/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨262000000000000000000,6,3165,(-1)⟩,(271/2048),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,6417180739295,(147449999/5000000),(294900001/10000000),(261828311/50000000)⟩) (.leaf ⟨⟨318000000000000000000,6,3269,(-1)⟩,(4329/32768),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,7235351079571,(148049999/5000000),(296100001/10000000),(525429413/100000000)⟩)) (.split (.leaf ⟨⟨385000000000000000000,6,3376,(-1)⟩,(271/2048),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,8076663742196,(148599999/5000000),(297200001/10000000),(13196441/2500000)⟩) (.leaf ⟨⟨465000000000000000000,6,3486,(-1)⟩,(541/4096),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,9106412940591,(149199999/5000000),(298400001/10000000),(52963029/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job12 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ12K4End7D2
