import S8.RealRows.ActualS8Row236
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle236

namespace ClosedCusp.Dyadic236PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(2283408163729/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨18000000000000000000,5,2015,(-5/4)⟩,(561/4096),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,762600393219,(136799999/5000000),(273600001/10000000),(260561029/50000000)⟩) (.leaf ⟨⟨14700000000000000000,5,2031,(-3/2)⟩,(539/4096),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,785825032787,(136949999/5000000),(273900001/10000000),(508640801/100000000)⟩)) (.split (.leaf ⟨⟨15500000000000000000,5,2048,(-3/2)⟩,(539/4096),⟨140737488355328,2040,0,0,0,(680313664674739/50000000000000)⟩,0,809756967930,(137099999/5000000),(274200001/10000000),(509095219/100000000)⟩) (.leaf ⟨⟨16200000000000000000,5,2064,(-3/2)⟩,(539/4096),⟨281474976710656,2064,0,0,0,(681053537074001/50000000000000)⟩,0,834417739004,(137249999/5000000),(274500001/10000000),(509549643/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K0End3D2

namespace ClosedCusp.Dyadic236PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(227315524263/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16700000000000000000,5,2015,(-5/4)⟩,(549/4096),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,877199251318,(137499999/5000000),(275000001/10000000),(253936279/50000000)⟩) (.leaf ⟨⟨17500000000000000000,5,2031,(-5/4)⟩,(549/4096),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,903913945702,(137649999/5000000),(275300001/10000000),(15885101/3125000)⟩)) (.split (.leaf ⟨⟨23600000000000000000,5,2048,(-1)⟩,(285/2048),⟨140737488355328,2040,0,0,0,(680313664674739/50000000000000)⟩,0,931442223652,(137799999/5000000),(275600001/10000000),(130418779/25000000)⟩) (.leaf ⟨⟨19300000000000000000,5,2064,(-5/4)⟩,(549/4096),⟨140737488355328,2064,0,0,0,(1361940623380703/100000000000000)⟩,0,959808862478,(137949999/5000000),(275900001/10000000),(509224597/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K4End7D2

namespace ClosedCusp.Dyadic236PriceJ5K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(17/75),(113096713827/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15500000000000000000,5,2015,(-5/4)⟩,(67/512),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,1029402857448,(138299999/5000000),(276600001/10000000),(493340901/100000000)⟩) (.leaf ⟨⟨16200000000000000000,5,2031,(-5/4)⟩,(67/512),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,1060752841722,(138449999/5000000),(276900001/10000000),(246894467/50000000)⟩)) (.split (.leaf ⟨⟨21900000000000000000,5,2048,(-1)⟩,(557/4096),⟨140737488355328,2040,0,0,0,(680313664674739/50000000000000)⟩,0,1093057575156,(138599999/5000000),(277200001/10000000),(506949097/100000000)⟩) (.leaf ⟨⟨22900000000000000000,5,2064,(-1)⟩,(557/4096),⟨140737488355328,2064,0,0,0,(1361940623380703/100000000000000)⟩,0,1126346134192,(138749999/5000000),(277500001/10000000),(507396037/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K8End11D2

namespace ClosedCusp.Dyadic236PriceJ5K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/75),(547/2400),(562680128409/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨18400000000000000000,5,2015,(-1)⟩,(17/128),⟨140737488355328,2012,0,0,0,(1357961546730503/100000000000000)⟩,0,1195995489345,(139049999/5000000),(278100001/10000000),(492247811/100000000)⟩) (.leaf ⟨⟨19300000000000000000,5,2031,(-1)⟩,(17/128),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,1232418974584,(139199999/5000000),(278400001/10000000),(492692027/100000000)⟩)) (.split (.leaf ⟨⟨20200000000000000000,5,2048,(-1)⟩,(17/128),⟨140737488355328,2040,0,0,0,(680313664674739/50000000000000)⟩,0,1269951720090,(139349999/5000000),(278700001/10000000),(98627249/20000000)⟩) (.leaf ⟨⟨21200000000000000000,5,2064,(-1)⟩,(543/4096),⟨140737488355328,2064,0,0,0,(1361940623380703/100000000000000)⟩,0,1308627507869,(139499999/5000000),(279000001/10000000),(246790233/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K12End15D2

namespace ClosedCusp.Dyadic236PriceJ5K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(547/2400),(11/48),(2239872776899/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨21900000000000000000,5,2015,(-3/4)⟩,(69/512),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,1389548513670,(139799999/5000000),(279600001/10000000),(245583487/50000000)⟩) (.leaf ⟨⟨17900000000000000000,5,2031,(-1)⟩,(265/2048),⟨140737488355328,2030,0,0,0,(1359964021716337/100000000000000)⟩,0,1431866566060,(139949999/5000000),(279900001/10000000),(239557059/50000000)⟩)) (.split (.leaf ⟨⟨18700000000000000000,5,2048,(-1)⟩,(265/2048),⟨140737488355328,2040,0,0,0,(680313664674739/50000000000000)⟩,0,1475473395013,(140099999/5000000),(280200001/10000000),(479555481/100000000)⟩) (.leaf ⟨⟨19700000000000000000,5,2064,(-1)⟩,(265/2048),⟨140737488355328,2064,0,0,0,(1361940623380703/100000000000000)⟩,0,1520408249619,(140249999/5000000),(280500001/10000000),(95999369/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K16End19D2

namespace ClosedCusp.Dyadic236PriceJ5K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/48),(553/2400),(2229022947127/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20300000000000000000,5,2015,(-3/4)⟩,(539/4096),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,1630650286563,(140599999/5000000),(281200001/10000000),(477004429/100000000)⟩) (.leaf ⟨⟨21300000000000000000,5,2031,(-3/4)⟩,(539/4096),⟨70368744177664,2030,0,0,0,(679879633103187/50000000000000)⟩,0,1680310981081,(140749999/5000000),(281500001/10000000),(477442049/100000000)⟩)) (.split (.leaf ⟨⟨22300000000000000000,5,2048,(-3/4)⟩,(539/4096),⟨70368744177664,2040,0,0,0,(1360421574309589/100000000000000)⟩,0,1731484068907,(140899999/5000000),(281800001/10000000),(47787967/10000000)⟩) (.leaf ⟨⟨23400000000000000000,5,2064,(-3/4)⟩,(539/4096),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,1784215609273,(141049999/5000000),(282100001/10000000),(119579323/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K20End23D2

namespace ClosedCusp.Dyadic236PriceJ5K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(553/2400),(139/600),(1109575083351/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨18800000000000000000,5,2015,(-3/4)⟩,(33/256),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,1894545340843,(141349999/5000000),(282700001/10000000),(231861001/50000000)⟩) (.leaf ⟨⟨19700000000000000000,5,2031,(-3/4)⟩,(527/4096),⟨70368744177664,2030,0,0,0,(679879633103187/50000000000000)⟩,0,1952242836252,(141499999/5000000),(283000001/10000000),(232078317/50000000)⟩)) (.split (.leaf ⟨⟨20600000000000000000,5,2048,(-3/4)⟩,(527/4096),⟨70368744177664,2040,0,0,0,(1360421574309589/100000000000000)⟩,0,2011697481995,(141649999/5000000),(283300001/10000000),(232295633/50000000)⟩) (.leaf ⟨⟨21600000000000000000,5,2064,(-3/4)⟩,(527/4096),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,2072962791264,(141799999/5000000),(283600001/10000000),(58128237/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K24End27D2

namespace ClosedCusp.Dyadic236PriceJ5K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(559/2400),(2208267367039/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨17400000000000000000,5,2015,(-3/4)⟩,(513/4096),⟨70368744177664,2012,0,0,0,(271551958340803/20000000000000)⟩,0,2223269553066,(142149999/5000000),(284300001/10000000),(45004937/10000000)⟩) (.leaf ⟨⟨18200000000000000000,5,2031,(-3/4)⟩,(513/4096),⟨70368744177664,2030,0,0,0,(679879633103187/50000000000000)⟩,0,2290978191158,(142299999/5000000),(284600001/10000000),(450480921/100000000)⟩)) (.split (.leaf ⟨⟨19100000000000000000,5,2048,(-3/4)⟩,(513/4096),⟨70368744177664,2040,0,0,0,(1360421574309589/100000000000000)⟩,0,2360748864268,(142449999/5000000),(284900001/10000000),(45091247/10000000)⟩) (.leaf ⟨⟨20000000000000000000,5,2064,(-3/4)⟩,(513/4096),⟨70368744177664,2064,0,0,0,(680866229085671/50000000000000)⟩,0,2432644370710,(142599999/5000000),(285200001/10000000),(225672009/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle236.bank) cert ActualS8Row236.row 237 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row236.row ActualS8Row236.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle236.bank) (BucketOracle.proves DyadicOracle236.sound pe) pe cert _ _ _ 237 rfl rfl (S8RowBasis.geometry 39).1 (S8RowBasis.geometry 39).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic236PriceJ5K28End31D2
