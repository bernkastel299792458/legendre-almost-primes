import S8.SignedAuxTree
import S8.RealRows.ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
namespace ClosedCusp.Tighter258.Signed.J9K12
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(131/480),(659/2400),(997961181267/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨113000000000000000000,6,4096,(-1/4)⟩,(27/512),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,7934525906728737,(366099999/10000000),(366100001/10000000),(21231547/12500000)⟩) (.leaf ⟨⟨211000000000000000000,6,4585,(-1/4)⟩,(107/2048),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,13081821635344890,(371099999/10000000),(371100001/10000000),(1070469/625000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K12

namespace ClosedCusp.Tighter258.Signed.J9K18
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(659/2400),(83/300),(398291807969/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨98600000000000000000,6,4096,(-1/4)⟩,(205/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,9887028100617406,(368299999/10000000),(368300001/10000000),(79883461/50000000)⟩) (.leaf ⟨⟨183000000000000000000,6,4585,(-1/4)⟩,(203/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,16300953533497806,(373299999/10000000),(373300001/10000000),(10073421/6250000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K18

namespace ClosedCusp.Tighter258.Signed.J9K24
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(83/300),(167/600),(1983350474177/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨88100000000000000000,6,4096,(-1/4)⟩,(3/64),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,13081821635344890,(371099999/10000000),(371100001/10000000),(147481331/100000000)⟩) (.leaf ⟨⟨164000000000000000000,6,4585,(-1/4)⟩,(95/2048),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,21785042383192396,(376199999/10000000),(376200001/10000000),(148571521/100000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K24

namespace ClosedCusp.Tighter258.Signed.J9K30
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(167/600),(673/2400),(123698851061/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨76600000000000000000,6,4096,(-1/4)⟩,(179/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,16464780840140802,(373399999/10000000),(186700001/5000000),(137862743/100000000)⟩) (.leaf ⟨⟨142000000000000000000,6,4585,(-1/4)⟩,(177/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,27145834388556068,(378399999/10000000),(189200001/5000000),(5569221/4000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K30

namespace ClosedCusp.Tighter258.Signed.J9K36
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(673/2400),(677/2400),(394368368387/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨68500000000000000000,6,4096,(-1/4)⟩,(167/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,21785042383192396,(376199999/10000000),(376200001/10000000),(25306819/20000000)⟩) (.leaf ⟨⟨127000000000000000000,6,4585,(-1/4)⟩,(165/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,36278439262253432,(381299999/10000000),(381300001/10000000),(12760259/10000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K36

namespace ClosedCusp.Tighter258.Signed.J9K42
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(677/2400),(136136190833333333333333567513/481245440000000000000000832000),(985970053497/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨64900000000000000000,6,4096,(-1/4)⟩,(169/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,27145834388556068,(378399999/10000000),(189200001/5000000),(66396623/50000000)⟩)
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K42

namespace ClosedCusp.Tighter258.Signed.J10K0
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(136136190833333333333333567513/481245440000000000000000832000),(91/320),(985790841083/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨58800000000000000000,6,4096,(-1/4)⟩,(41/1024),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,30302299632253424,(379499999/10000000),(379500001/10000000),(25681319/20000000)⟩)
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job10 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J10K0

namespace ClosedCusp.Tighter258.Signed.J10K6
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(91/320),(229/800),(1230312057/625000000),0,0⟩
private def cert : MovingMix.Tree := (.leaf ⟨⟨51800000000000000000,6,4096,(-1/4)⟩,(155/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,37011312349430072,(381499999/10000000),(381500001/10000000),(120571357/100000000)⟩)
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job10 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J10K6
