import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ7K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(12757810833333333333333355361/60155680000000000000000104000),(341/1600),(2395231834253/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨94300000000000000000,6,3165,(-3)⟩,(2165/16384),⟨9007199254740992,3164,0,0,0,(718398141603569/50000000000000)⟩,0,940803373629,(137849999/5000000),(275700001/10000000),(7529377/1250000)⟩) (.leaf ⟨⟨114000000000000000000,6,3269,(-3)⟩,(271/2048),⟨18014398509481984,3260,0,0,0,(1443136200284043/100000000000000)⟩,0,1050198174596,(138399999/5000000),(276800001/10000000),(151253387/25000000)⟩)) (.split (.leaf ⟨⟨139000000000000000000,6,3376,(-3)⟩,(271/2048),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,1172313191937,(138949999/5000000),(277900001/10000000),(607676917/100000000)⟩) (.leaf ⟨⟨169000000000000000000,6,3486,(-3)⟩,(8675/65536),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1308627507869,(139499999/5000000),(279000001/10000000),(152585067/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ7K0End3D2

namespace ClosedCusp.Dyadic250PriceJ7K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(341/1600),(343/1600),(1192801028251/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨86900000000000000000,6,3165,(-3)⟩,(529/4096),⟨9007199254740992,3164,0,0,0,(718398141603569/50000000000000)⟩,0,1071413585016,(138499999/5000000),(277000001/10000000),(589132263/100000000)⟩) (.leaf ⟨⟨105000000000000000000,6,3269,(-3)⟩,(8467/65536),⟨9007199254740992,3260,0,0,0,(1443048128032823/100000000000000)⟩,0,1195995489345,(139049999/5000000),(278100001/10000000),(591777749/100000000)⟩)) (.split (.leaf ⟨⟨128000000000000000000,6,3376,(-3)⟩,(265/2048),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,1335063537124,(139599999/5000000),(279200001/10000000),(594423233/100000000)⟩) (.leaf ⟨⟨155000000000000000000,6,3486,(-3)⟩,(265/2048),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1490302149161,(140149999/5000000),(280300001/10000000),(149267179/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ7K4End7D2

namespace ClosedCusp.Dyadic250PriceJ7K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(343/1600),(22971780833333333333333372989/106943431111111111111111296000),(1185033077347/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨108000000000000000000,6,3165,(-11/4)⟩,(67/512),⟨9007199254740992,3164,0,0,0,(718398141603569/50000000000000)⟩,0,1257315489345,(139299999/5000000),(278600001/10000000),(58674501/10000000)⟩) (.leaf ⟨⟨131000000000000000000,6,3269,(-11/4)⟩,(67/512),⟨9007199254740992,3260,0,0,0,(1443048128032823/100000000000000)⟩,0,1417619255679,(139899999/5000000),(279800001/10000000),(588651821/100000000)⟩)) (.split (.leaf ⟨⟨124000000000000000000,6,3376,(-3)⟩,(8225/65536),⟨18014398509481984,3374,0,0,0,(724816847120703/50000000000000)⟩,0,1582457287374,(140449999/5000000),(280900001/10000000),(577777431/100000000)⟩) (.leaf ⟨⟨151000000000000000000,6,3486,(-3)⟩,(8231/65536),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1766462367334,(140999999/5000000),(282000001/10000000),(580400739/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job7 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ7K8End9D2

namespace ClosedCusp.Dyadic250PriceJ8K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(22971780833333333333333372989/106943431111111111111111296000),(259/1200),(118380958007/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨130000000000000000000,6,3165,(-5/2)⟩,(69/512),⟨9007199254740992,3164,0,0,0,(718398141603569/50000000000000)⟩,0,1335063537124,(139599999/5000000),(279200001/10000000),(29724739/5000000)⟩) (.leaf ⟨⟨158000000000000000000,6,3269,(-5/2)⟩,(2209/16384),⟨9007199254740992,3260,0,0,0,(1443048128032823/100000000000000)⟩,0,1490302149161,(140149999/5000000),(280300001/10000000),(597116479/100000000)⟩)) (.split (.leaf ⟨⟨149000000000000000000,6,3376,(-11/4)⟩,(531/4096),⟨9007199254740992,3374,0,0,0,(362385221643337/25000000000000)⟩,0,1663591607466,(140699999/5000000),(281400001/10000000),(293082807/50000000)⟩) (.leaf ⟨⟨181000000000000000000,6,3486,(-11/4)⟩,(8501/65536),⟨18014398509481984,3470,0,0,0,(727134096852591/50000000000000)⟩,0,1857030829614,(141249999/5000000),(282500001/10000000),(294392301/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ8K0End3D2

namespace ClosedCusp.Dyadic250PriceJ8K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(259/1200),(521/2400),(1179086151157/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨120000000000000000000,6,3165,(-5/2)⟩,(135/1024),⟨4503599627370496,3164,0,0,0,(1436692197371919/100000000000000)⟩,0,1520408249619,(140249999/5000000),(280500001/10000000),(290751693/50000000)⟩) (.leaf ⟨⟨113000000000000000000,6,3269,(-11/4)⟩,(8289/65536),⟨9007199254740992,3260,0,0,0,(1443048128032823/100000000000000)⟩,0,1714255514561,(140849999/5000000),(281700001/10000000),(284993281/50000000)⟩)) (.split (.leaf ⟨⟨177000000000000000000,6,3376,(-5/2)⟩,(135/1024),⟨9007199254740992,3374,0,0,0,(362385221643337/25000000000000)⟩,0,1913585838067,(141399999/5000000),(282800001/10000000),(146499403/25000000)⟩) (.leaf ⟨⟨167000000000000000000,6,3486,(-11/4)⟩,(519/4096),⟨9007199254740992,3470,0,0,0,(363542979189883/25000000000000)⟩,0,2136093906975,(141949999/5000000),(283900001/10000000),(575187737/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ8K4End7D2

namespace ClosedCusp.Dyadic250PriceJ8K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(521/2400),(104683540833333333333333514013/481245440000000000000000832000),(2343003641729/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨150000000000000000000,6,3165,(-9/4)⟩,(547/4096),⟨4503599627370496,3164,0,0,0,(1436692197371919/100000000000000)⟩,0,1802147274261,(141099999/5000000),(282200001/10000000),(578468767/100000000)⟩) (.leaf ⟨⟨182000000000000000000,6,3269,(-9/4)⟩,(547/4096),⟨4503599627370496,3260,0,0,0,(360734675599581/25000000000000)⟩,0,2011697481995,(141649999/5000000),(283300001/10000000),(116210743/20000000)⟩)) (.split (.leaf ⟨⟨172000000000000000000,6,3376,(-5/2)⟩,(263/2048),⟨9007199254740992,3374,0,0,0,(362385221643337/25000000000000)⟩,0,2245613783548,(142199999/5000000),(284400001/10000000),(570283499/100000000)⟩) (.leaf ⟨⟨208000000000000000000,6,3486,(-5/2)⟩,(263/2048),⟨9007199254740992,3470,0,0,0,(363542979189883/25000000000000)⟩,0,2506729421295,(142749999/5000000),(285500001/10000000),(572865263/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job8 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ8K8End9D2

namespace ClosedCusp.Dyadic250PriceJ9K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(104683540833333333333333514013/481245440000000000000000832000),(7/32),(1170910567571/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨107000000000000000000,6,3165,(-5/2)⟩,(521/4096),⟨4503599627370496,3164,0,0,0,(1436692197371919/100000000000000)⟩,0,1894545340843,(141349999/5000000),(282700001/10000000),(560096977/100000000)⟩) (.leaf ⟨⟨168000000000000000000,6,3269,(-9/4)⟩,(271/2048),⟨4503599627370496,3260,0,0,0,(360734675599581/25000000000000)⟩,0,2136093906975,(141949999/5000000),(283900001/10000000),(115051537/20000000)⟩)) (.split (.leaf ⟨⟨203000000000000000000,6,3376,(-9/4)⟩,(271/2048),⟨9007199254740992,3374,0,0,0,(362385221643337/25000000000000)⟩,0,2384474784797,(142499999/5000000),(285000001/10000000),(36114677/6250000)⟩) (.leaf ⟨⟨192000000000000000000,6,3486,(-5/2)⟩,(521/4096),⟨9007199254740992,3470,0,0,0,(363542979189883/25000000000000)⟩,0,2661736911831,(143049999/5000000),(286100001/10000000),(567122311/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ9K0End3D2

namespace ClosedCusp.Dyadic250PriceJ9K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(11/50),(2329502384357/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨164000000000000000000,6,3165,(-2)⟩,(549/4096),⟨4503599627370496,3164,0,0,0,(1436692197371919/100000000000000)⟩,0,2223269553066,(142149999/5000000),(284300001/10000000),(571203477/100000000)⟩) (.leaf ⟨⟨154000000000000000000,6,3269,(-9/4)⟩,(8433/65536),⟨4503599627370496,3260,0,0,0,(360734675599581/25000000000000)⟩,0,2506729421295,(142749999/5000000),(285500001/10000000),(559831817/100000000)⟩)) (.split (.leaf ⟨⟨241000000000000000000,6,3376,(-2)⟩,(549/4096),⟨4503599627370496,3374,0,0,0,(1449425747156419/100000000000000)⟩,0,2798207081565,(143299999/5000000),(286600001/10000000),(575619927/100000000)⟩) (.leaf ⟨⟨227000000000000000000,6,3486,(-9/4)⟩,(33/256),⟨9007199254740992,3470,0,0,0,(363542979189883/25000000000000)⟩,0,3123577201754,(143849999/5000000),(287700001/10000000),(564942539/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job9 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ9K4End7D2
