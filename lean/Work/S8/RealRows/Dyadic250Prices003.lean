import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ12K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(73/320),(8455819166666666666666681251/37018880000000000000000064000),(2239976891041/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨257000000000000000000,6,3165,(-1)⟩,(529/4096),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,7530631358682,(148249999/5000000),(296500001/10000000),(101834813/20000000)⟩) (.leaf ⟨⟨312000000000000000000,6,3269,(-1)⟩,(529/4096),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,8490763147318,(148849999/5000000),(297700001/10000000),(63866943/12500000)⟩)) (.split (.leaf ⟨⟨377000000000000000000,6,3376,(-1)⟩,(529/4096),⟨2251799813685248,3374,0,0,0,(724641615745869/50000000000000)⟩,0,9573308716108,(149449999/5000000),(298900001/10000000),(512697047/100000000)⟩) (.leaf ⟨⟨456000000000000000000,6,3486,(-1)⟩,(33/256),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,10793875436609,(150049999/5000000),(300100001/10000000),(20578343/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job12 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ12K8End9D2

namespace ClosedCusp.Dyadic250PriceJ13K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(8455819166666666666666681251/37018880000000000000000064000),(551/2400),(448046605501/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨239000000000000000000,6,3165,(-1)⟩,(263/2048),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,7837962254587,(148449999/5000000),(296900001/10000000),(505651571/100000000)⟩) (.leaf ⟨⟨371000000000000000000,6,3269,(-3/4)⟩,(273/2048),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,8837277764845,(149049999/5000000),(298100001/10000000),(259932639/50000000)⟩)) (.split (.leaf ⟨⟨349000000000000000000,6,3376,(-1)⟩,(263/2048),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,9964002856395,(149649999/5000000),(299300001/10000000),(12729229/2500000)⟩) (.leaf ⟨⟨423000000000000000000,6,3486,(-1)⟩,(525/4096),⟨2251799813685248,3470,0,0,0,(726952527845771/50000000000000)⟩,0,11234381849713,(150249999/5000000),(300500001/10000000),(510927981/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job13 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ13K0End3D2

namespace ClosedCusp.Dyadic250PriceJ13K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(551/2400),(442323650833333333333334096177/1924981760000000000000003328000),(1113671479523/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨303000000000000000000,6,3165,(-3/4)⟩,(535/4096),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,9106412940591,(149199999/5000000),(298400001/10000000),(504670619/100000000)⟩) (.leaf ⟨⟨366000000000000000000,6,3269,(-3/4)⟩,(535/4096),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,10267451919698,(149799999/5000000),(299600001/10000000),(253207639/50000000)⟩)) (.split (.leaf ⟨⟨443000000000000000000,6,3376,(-3/4)⟩,(267/2048),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,11576519713202,(150399999/5000000),(300800001/10000000),(508159957/100000000)⟩) (.leaf ⟨⟨536000000000000000000,6,3486,(-3/4)⟩,(267/2048),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,13052489528882,(150999999/5000000),(302000001/10000000),(254952327/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job13 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ13K4End4D2

namespace ClosedCusp.Dyadic250PriceJ14K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(442323650833333333333334096177/1924981760000000000000003328000),(277/1200),(445685888827/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨283000000000000000000,6,3165,(-3/4)⟩,(533/4096),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,9383744502685,(149349999/5000000),(298700001/10000000),(100424531/20000000)⟩) (.leaf ⟨⟨266000000000000000000,6,3269,(-1)⟩,(1/8),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,10580142382802,(149949999/5000000),(299900001/10000000),(49160901/10000000)⟩)) (.split (.leaf ⟨⟨413000000000000000000,6,3376,(-3/4)⟩,(133/1024),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,11929077225871,(150549999/5000000),(301100001/10000000),(505608473/100000000)⟩) (.leaf ⟨⟨500000000000000000000,6,3486,(-3/4)⟩,(133/1024),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,13316167308051,(151099999/5000000),(302200001/10000000),(50798743/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job14 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ14K0End3D2

namespace ClosedCusp.Dyadic250PriceJ14K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(277/1200),(74157450833333333333333461217/320830293333333333333333888000),(2217621767039/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨277000000000000000000,6,3165,(-3/4)⟩,(523/4096),⟨1125899906842624,3164,0,0,0,(1436402968759477/100000000000000)⟩,0,10686474581524,(149999999/5000000),(300000001/10000000),(490545381/100000000)⟩) (.leaf ⟨⟨335000000000000000000,6,3269,(-3/4)⟩,(523/4096),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,12048966445151,(150599999/5000000),(301200001/10000000),(98455617/20000000)⟩)) (.split (.leaf ⟨⟨405000000000000000000,6,3376,(-3/4)⟩,(261/2048),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,13585171731694,(151199999/5000000),(302400001/10000000),(15437837/3125000)⟩) (.leaf ⟨⟨490000000000000000000,6,3486,(-3/4)⟩,(261/2048),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,15317238355650,(151799999/5000000),(303600001/10000000),(495743477/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job14 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ14K4End4D2

namespace ClosedCusp.Dyadic250PriceJ15K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(74157450833333333333333461217/320830293333333333333333888000),(557/2400),(69285942297/31250000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨261000000000000000000,6,3165,(-3/4)⟩,(65/512),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,11122597882583,(150199999/5000000),(300400001/10000000),(487063183/100000000)⟩) (.leaf ⟨⟨315000000000000000000,6,3269,(-3/4)⟩,(65/512),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,12540694093996,(150799999/5000000),(301600001/10000000),(244396429/50000000)⟩)) (.split (.leaf ⟨⟨381000000000000000000,6,3376,(-3/4)⟩,(65/512),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,14139593107601,(151399999/5000000),(302800001/10000000),(490522523/100000000)⟩) (.leaf ⟨⟨461000000000000000000,6,3486,(-3/4)⟩,(519/4096),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,15942346711433,(151999999/5000000),(304000001/10000000),(492252177/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job15 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ15K0End3D2

namespace ClosedCusp.Dyadic250PriceJ15K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(557/2400),(447565759166666666666667438427/1924981760000000000000003328000),(1103510964577/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨253000000000000000000,6,3165,(-3/4)⟩,(127/1024),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,12666730164992,(150849999/5000000),(301700001/10000000),(95209403/20000000)⟩) (.leaf ⟨⟨306000000000000000000,6,3269,(-3/4)⟩,(127/1024),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,14281698380834,(151449999/5000000),(302900001/10000000),(238883689/50000000)⟩)) (.split (.leaf ⟨⟨371000000000000000000,6,3376,(-3/4)⟩,(4057/32768),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,16102569959597,(152049999/5000000),(304100001/10000000),(95897543/20000000)⟩) (.leaf ⟨⟨448000000000000000000,6,3486,(-3/4)⟩,(507/4096),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,18155596931782,(152649999/5000000),(305300001/10000000),(240604013/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job15 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ15K4End5D2

namespace ClosedCusp.Dyadic250PriceJ16K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(447565759166666666666667438427/1924981760000000000000003328000),(187/800),(1103344474719/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨234000000000000000000,6,3165,(-3/4)⟩,(505/4096),⟨562949953421312,3164,0,0,0,(359051308595283/25000000000000)⟩,0,13316167308051,(151099999/5000000),(302200001/10000000),(235834011/50000000)⟩) (.leaf ⟨⟨283000000000000000000,6,3269,(-3/4)⟩,(63/512),⟨1125899906842624,3260,0,0,0,(180329413859797/12500000000000)⟩,0,15013936714931,(151699999/5000000),(303400001/10000000),(29586501/6250000)⟩)) (.split (.leaf ⟨⟨341000000000000000000,6,3376,(-3/4)⟩,(63/512),⟨1125899906842624,3374,0,0,0,(1449107230544061/100000000000000)⟩,0,16928166375897,(152299999/5000000),(304600001/10000000),(475099979/100000000)⟩) (.leaf ⟨⟨413000000000000000000,6,3486,(-3/4)⟩,(503/4096),⟨1125899906842624,3470,0,0,0,(181715378839367/12500000000000)⟩,0,19086454291836,(152899999/5000000),(305800001/10000000),(47681591/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job16 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ16K0End3D2
