import S8.RealRows.ActualS8Row250
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle250

namespace ClosedCusp.Dyadic250PriceJ45K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(437/1600),(439/1600),(1988080529579/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨27500000000000000000,5,3165,(-1/4)⟩,(213/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,2614894114445696,(354999999/10000000),(355000001/10000000),(157714563/100000000)⟩) (.leaf ⟨⟨39300000000000000000,5,3376,(-1/4)⟩,(53/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,3494616372821250,(357899999/10000000),(357900001/10000000),(9900037/6250000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job45 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ45K4End7D2

namespace ClosedCusp.Dyadic250PriceJ45K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(439/1600),(441/1600),(248001005161/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨25300000000000000000,5,3165,(-1/4)⟩,(103/2048),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,3068606669794517,(178299999/5000000),(356600001/10000000),(75258633/50000000)⟩) (.leaf ⟨⟨36200000000000000000,5,3376,(-1/4)⟩,(51/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,4100970303451721,(359499999/10000000),(359500001/10000000),(1889997/1250000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job45 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ45K8End11D2

namespace ClosedCusp.Dyadic250PriceJ45K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(441/1600),(443/1600),(396009747309/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨23400000000000000000,5,3165,(-1/4)⟩,(197/4096),⟨35184372088832,3164,0,0,0,(717420052181247/50000000000000)⟩,0,3637234372501478,(358299999/10000000),(358300001/10000000),(143203197/100000000)⟩) (.leaf ⟨⟨33400000000000000000,5,3376,(-1/4)⟩,(49/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,4812533232715162,(361099999/10000000),(361100001/10000000),(144180033/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job45 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ45K12End15D2

namespace ClosedCusp.Dyadic250PriceJ45K16End17D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(443/1600),(33378784166666666666666724097/120311360000000000000000208000),(1974116127541/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨22500000000000000000,5,3165,(-1/4)⟩,(95/2048),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,4268334076475576,(359899999/10000000),(359900001/10000000),(68188121/50000000)⟩) (.leaf ⟨⟨32200000000000000000,5,3376,(-1/4)⟩,(47/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,5704318987877773,(362799999/10000000),(362800001/10000000),(68525053/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job45 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ45K16End17D2

namespace ClosedCusp.Dyadic250PriceJ46K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33378784166666666666666724097/120311360000000000000000208000),(167/600),(1973212824647/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨27300000000000000000,5,3165,(0)⟩,(205/4096),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,4577823217346217,(360599999/10000000),(360600001/10000000),(109223/78125)⟩) (.leaf ⟨⟨39000000000000000000,5,3376,(0)⟩,(51/1024),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,6117928782982685,(363499999/10000000),(363500001/10000000),(70233359/50000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job46 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ46K0End3D2

namespace ClosedCusp.Dyadic250PriceJ46K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/600),(671/2400),(1971392404443/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨25200000000000000000,5,3165,(0)⟩,(199/4096),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,5161481264644815,(361799999/10000000),(361800001/10000000),(67406773/50000000)⟩) (.leaf ⟨⟨35900000000000000000,5,3376,(0)⟩,(99/2048),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,6897945440999801,(364699999/10000000),(364700001/10000000),(135471543/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job46 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ46K4End7D2

namespace ClosedCusp.Dyadic250PriceJ46K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(671/2400),(337/1200),(1968098490487/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨18000000000000000000,5,3165,(-1/4)⟩,(171/4096),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,6057054374481269,(363399999/10000000),(181700001/5000000),(24421253/20000000)⟩) (.leaf ⟨⟨25700000000000000000,5,3376,(-1/4)⟩,(85/2048),⟨35184372088832,3374,0,0,0,(361850892634779/25000000000000)⟩,0,8094813962521693,(366299999/10000000),(366300001/10000000),(122767279/100000000)⟩))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job46 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ46K8End11D2

namespace ClosedCusp.Dyadic250PriceJ46K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(337/1200),(677/2400),(1968646184389/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨21400000000000000000,5,3165,(0)⟩,(3/64),⟨17592186044416,3164,0,0,0,(286857301451573/20000000000000)⟩,0,7108019154642244,(364999999/10000000),(365000001/10000000),(32618911/25000000)⟩)
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle250.bank) cert ActualS8Row250.row 254 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row250.row ActualS8Row250.job46 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle250.bank) (BucketOracle.proves DyadicOracle250.sound pe) pe cert _ _ _ 254 rfl rfl (S8RowBasis.geometry 44).1 (S8RowBasis.geometry 44).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic250PriceJ46K12End15D2
