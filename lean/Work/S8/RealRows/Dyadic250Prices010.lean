import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ41K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(107/400),(171904389166666666666666962559/641660586666666666666667776000),(2006200499281/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨41900000000000000000,5,3165,(-1/4)⟩,(253/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1260140981885343,(347699999/10000000),(173850001/5000000),(192741523/100000000)⟩) (.leaf ⟨⟨60100000000000000000,5,3376,(-1/4)⟩,(63/1024),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,1667330100880658,(350499999/10000000),(350500001/10000000),(6055813/3125000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job41 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ41K4End4D2

namespace ClosedCusp.Dyadic250PriceJ42K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171904389166666666666666962559/641660586666666666666667776000),(43/160),(100297635193/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨39600000000000000000,5,3165,(-1/4)⟩,(251/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1324749791614961,(348199999/10000000),(348200001/10000000),(47544801/25000000)⟩) (.leaf ⟨⟨56900000000000000000,5,3376,(-1/4)⟩,(249/4096),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,1752815943173564,(350999999/10000000),(351000001/10000000),(191220891/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job42 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ42K0End3D2

namespace ClosedCusp.Dyadic250PriceJ42K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/160),(259167110833333333333333779401/962490880000000000000001664000),(2001907495371/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨38300000000000000000,5,3165,(-1/4)⟩,(245/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1478789141224739,(349299999/10000000),(349300001/10000000),(36940159/20000000)⟩) (.leaf ⟨⟨55000000000000000000,5,3376,(-1/4)⟩,(61/1024),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,1956629998915331,(352099999/10000000),(352100001/10000000),(18573669/10000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job42 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ42K4End5D2

namespace ClosedCusp.Dyadic250PriceJ43K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(259167110833333333333333779401/962490880000000000000001664000),(649/2400),(500400527323/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨35600000000000000000,5,3165,(-1/4)⟩,(15/256),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1586013452313430,(349999999/10000000),(350000001/10000000),(181299571/100000000)⟩) (.leaf ⟨⟨51000000000000000000,5,3376,(-1/4)⟩,(239/4096),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,2098501681524122,(352799999/10000000),(352800001/10000000),(182331869/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job43 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ43K0End3D2

namespace ClosedCusp.Dyadic250PriceJ43K4End5D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(649/2400),(520955275833333333333334229927/1924981760000000000000003328000),(1994570280293/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨35100000000000000000,5,3165,(-1/4)⟩,(231/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1842684738325442,(351499999/10000000),(351500001/10000000),(17404983/10000000)⟩) (.leaf ⟨⟨50300000000000000000,5,3376,(-1/4)⟩,(115/2048),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,2438111112017604,(354299999/10000000),(354300001/10000000),(7002937/4000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job43 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ43K4End5D2

namespace ClosedCusp.Dyadic250PriceJ44K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(520955275833333333333334229927/1924981760000000000000003328000),(87/320),(1996815755799/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨32400000000000000000,5,3165,(-1/4)⟩,(115/2048),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,1898802843254403,(351799999/10000000),(351800001/10000000),(172652997/100000000)⟩) (.leaf ⟨⟨46300000000000000000,5,3376,(-1/4)⟩,(229/4096),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,2512362649660994,(354599999/10000000),(354600001/10000000),(43418753/25000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job44 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ44K0End3D2

namespace ClosedCusp.Dyadic250PriceJ44K4End4D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/320),(43631360833333333333333408421/160415146666666666666666944000),(1989136709253/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨32100000000000000000,5,3165,(-1/4)⟩,(111/2048),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,2228265778429209,(353399999/10000000),(176700001/5000000),(82547499/50000000)⟩) (.leaf ⟨⟨46000000000000000000,5,3376,(-1/4)⟩,(55/1024),⟨70368744177664,3374,0,0,0,(1447894667774879/100000000000000)⟩,0,2948284881250955,(356199999/10000000),(356200001/10000000),(83053339/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job44 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ44K4End4D2

namespace ClosedCusp.Dyadic250PriceJ45K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43631360833333333333333408421/160415146666666666666666944000),(437/1600),(398338394797/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨29800000000000000000,5,3165,(-1/4)⟩,(221/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,2250660221810352,(353499999/10000000),(353500001/10000000),(164560103/100000000)⟩) (.leaf ⟨⟨42700000000000000000,5,3376,(-1/4)⟩,(55/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,3007844186632858,(356399999/10000000),(356400001/10000000),(165248383/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job45 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ45K0End3D2
