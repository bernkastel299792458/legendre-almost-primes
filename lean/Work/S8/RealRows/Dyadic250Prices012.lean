import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ46K16End17D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(677/2400),(136136190833333333333333567513/481245440000000000000000832000),(981788434539/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨20300000000000000000,5,3165,(0)⟩,(23/512),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,8425169587275550,(366699999/10000000),(366700001/10000000),(61864547/50000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job46 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ46K16End17D2

namespace ClosedCusp.Dyadic250PriceJ47K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(136136190833333333333333567513/481245440000000000000000832000),(227/800),(245190594373/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨19200000000000000000,5,3165,(0)⟩,(179/4096),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,9311252407712358,(367699999/10000000),(183850001/5000000),(119748601/100000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job47 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ47K0End3D2

namespace ClosedCusp.Dyadic250PriceJ47K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(227/800),(57/200),(980126987869/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨17700000000000000000,5,3165,(0)⟩,(87/2048),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,10393946871236664,(368799999/10000000),(368800001/10000000),(115469799/100000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job47 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ47K4End7D2

namespace ClosedCusp.Dyadic250PriceJ47K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(57/200),(229/800),(1956927030611/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨16300000000000000000,5,3165,(0)⟩,(167/4096),⟨8796093022208,3164,0,0,0,(1433610833216631/100000000000000)⟩,0,12197409645907496,(370399999/10000000),(370400001/10000000),(109410077/100000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job47 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ47K8End11D2

namespace ClosedCusp.Dyadic250PriceJ47K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(229/800),(23/80),(1953433865887/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨15000000000000000000,5,3165,(0)⟩,(79/2048),⟨8796093022208,3164,0,0,0,(1433610833216631/100000000000000)⟩,0,14457648826836002,(372099999/10000000),(372100001/10000000),(51637661/50000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job47 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ47K12End15D2

namespace ClosedCusp.Dyadic250PriceJ47K16End18D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(23/80),(7708735833333333333333346591/26735857777777777777777824000),(487278473299/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨14200000000000000000,5,3165,(0)⟩,(151/4096),⟨8796093022208,3164,0,0,0,(1433610833216631/100000000000000)⟩,0,16966208067273984,(373699999/10000000),(373700001/10000000),(48783779/50000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job47 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ47K16End18D2

namespace ClosedCusp.Dyadic250PriceJ48K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7708735833333333333333346591/26735857777777777777777824000),(463/1600),(973824820669/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨13300000000000000000,5,3165,(0)⟩,(73/2048),⟨8796093022208,3164,0,0,0,(1433610833216631/100000000000000)⟩,0,18939006004340328,(187399999/5000000),(374800001/10000000),(11723019/12500000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job48 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ48K0End3D2

namespace ClosedCusp.Dyadic250PriceJ48K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(463/1600),(93/320),(1945851403481/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨12200000000000000000,5,3165,(0)⟩,(141/4096),⟨8796093022208,3164,0,0,0,(1433610833216631/100000000000000)⟩,0,21568277589698256,(376099999/10000000),(376100001/10000000),(89325009/100000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job48 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ48K4End7D2
