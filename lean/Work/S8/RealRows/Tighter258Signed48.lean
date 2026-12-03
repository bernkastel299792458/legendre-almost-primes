import S8.SignedAuxTree
import S8.RealRows.ActualS8Row258
set_option maxHeartbeats 0
set_option maxRecDepth 300000
namespace ClosedCusp.Tighter258.Signed.J7K32
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(617/2400),(619/2400),(2056828338029/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨270000000000000000000,6,4096,(-1/2)⟩,(305/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,952394066050995,(344899999/10000000),(344900001/10000000),(5280231/2000000)⟩) (.leaf ⟨⟨372000000000000000000,6,4334,(-1/2)⟩,(19/256),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1198683180988555,(347199999/10000000),(347200001/10000000),(265606379/100000000)⟩)) (.split (.leaf ⟨⟨512000000000000000000,6,4585,(-1/2)⟩,(19/256),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,1508662663494499,(349499999/10000000),(349500001/10000000),(267201089/100000000)⟩) (.leaf ⟨⟨705000000000000000000,6,4852,(-1/2)⟩,(303/4096),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,1917886129089000,(351899999/10000000),(351900001/10000000),(53675653/20000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job7 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J7K32

namespace ClosedCusp.Tighter258.Signed.J7K34
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(619/2400),(31/120),(2051503842437/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨262000000000000000000,6,4096,(-1/2)⟩,(299/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1063136610367883,(345999999/10000000),(346000001/10000000),(128745001/50000000)⟩) (.leaf ⟨⟨361000000000000000000,6,4334,(-1/2)⟩,(149/2048),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1338063748365405,(348299999/10000000),(348300001/10000000),(129536949/50000000)⟩)) (.split (.leaf ⟨⟨498000000000000000000,6,4585,(-1/2)⟩,(297/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,1701012403185399,(350699999/10000000),(350700001/10000000),(65061541/25000000)⟩) (.leaf ⟨⟨686000000000000000000,6,4852,(-1/2)⟩,(37/512),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,2140894227539301,(352999999/10000000),(353000001/10000000),(261829909/100000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job7 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J7K34

namespace ClosedCusp.Tighter258.Signed.J8K0
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(248682894166666666666667094901/962490880000000000000001664000),(311/1200),(512645261569/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨248000000000000000000,6,4096,(-1/2)⟩,(295/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1128877306858967,(173299999/5000000),(346600001/10000000),(126982203/50000000)⟩) (.leaf ⟨⟨341000000000000000000,6,4334,(-1/2)⟩,(295/4096),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1420804989621864,(348899999/10000000),(348900001/10000000),(31942771/12500000)⟩)) (.split (.leaf ⟨⟨470000000000000000000,6,4585,(-1/2)⟩,(147/2048),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,1806197135829211,(351299999/10000000),(351300001/10000000),(64177901/25000000)⟩) (.leaf ⟨⟨647000000000000000000,6,4852,(-1/2)⟩,(293/4096),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,2273279733089232,(353599999/10000000),(353600001/10000000),(8071537/3125000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K0

namespace ClosedCusp.Tighter258.Signed.J8K2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(311/1200),(623/2400),(2045753675189/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨241000000000000000000,6,4096,(-1/2)⟩,(145/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1247602369616091,(347599999/10000000),(347600001/10000000),(15505071/6250000)⟩) (.leaf ⟨⟨332000000000000000000,6,4334,(-1/2)⟩,(289/4096),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1586013452313430,(349999999/10000000),(350000001/10000000),(249245339/100000000)⟩)) (.split (.leaf ⟨⟨457000000000000000000,6,4585,(-1/2)⟩,(9/128),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2016218253651770,(352399999/10000000),(352400001/10000000),(250409949/100000000)⟩) (.leaf ⟨⟨629000000000000000000,6,4852,(-1/2)⟩,(287/4096),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,2537612314066105,(354699999/10000000),(354700001/10000000),(125988357/50000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K2

namespace ClosedCusp.Tighter258.Signed.J8K4
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(623/2400),(25/96),(81789209879/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨228000000000000000000,6,4096,(-1/2)⟩,(143/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1324749791614961,(348199999/10000000),(348200001/10000000),(122360933/50000000)⟩) (.leaf ⟨⟨314000000000000000000,6,4334,(-1/2)⟩,(285/4096),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1684087046978980,(350599999/10000000),(350600001/10000000),(122941773/50000000)⟩)) (.split (.leaf ⟨⟨555000000000000000000,6,4585,(-1/4)⟩,(19/256),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2119591974049843,(352899999/10000000),(352900001/10000000),(255917203/100000000)⟩) (.leaf ⟨⟨763000000000000000000,6,4852,(-1/4)⟩,(303/4096),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,2694529496038937,(355299999/10000000),(355300001/10000000),(64267581/25000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K4

namespace ClosedCusp.Tighter258.Signed.J8K6
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(25/96),(629/2400),(2050026286173/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨204000000000000000000,6,4096,(-1/2)⟩,(145/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1478789141224739,(349299999/10000000),(349300001/10000000),(124592213/50000000)⟩) (.leaf ⟨⟨386000000000000000000,6,4585,(-1/2)⟩,(9/128),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2389833277374106,(177049999/5000000),(354100001/10000000),(6286869/2500000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K6

namespace ClosedCusp.Tighter258.Signed.J8K8
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(313/1200),(157/600),(101966397211/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨269000000000000000000,6,4096,(-1/4)⟩,(297/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1570232354786859,(349899999/10000000),(349900001/10000000),(121753647/50000000)⟩) (.leaf ⟨⟨370000000000000000000,6,4334,(-1/4)⟩,(37/512),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,1996156546829963,(176149999/5000000),(352300001/10000000),(244652231/100000000)⟩)) (.split (.leaf ⟨⟨509000000000000000000,6,4585,(-1/4)⟩,(295/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2512362649660994,(354599999/10000000),(354600001/10000000),(123097249/50000000)⟩) (.leaf ⟨⟨546000000000000000000,6,4852,(-1/2)⟩,(137/2048),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,3193838883680777,(356999999/10000000),(357000001/10000000),(239038777/100000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K8

namespace ClosedCusp.Tighter258.Signed.J8K10
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(157/600),(629/2400),(2032624525839/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨262000000000000000000,6,4096,(-1/4)⟩,(145/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1752815943173564,(350999999/10000000),(351000001/10000000),(47458127/20000000)⟩) (.leaf ⟨⟨360000000000000000000,6,4334,(-1/4)⟩,(289/4096),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,2228265778429209,(353399999/10000000),(176700001/5000000),(238429857/100000000)⟩)) (.split (.leaf ⟨⟨495000000000000000000,6,4585,(-1/4)⟩,(9/128),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2832680977518381,(355799999/10000000),(355800001/10000000),(47913877/20000000)⟩) (.leaf ⟨⟨681000000000000000000,6,4852,(-1/4)⟩,(9/128),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,3565212306431692,(358099999/10000000),(358100001/10000000),(241099813/100000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K10

namespace ClosedCusp.Tighter258.Signed.J8K12End13D3
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(629/2400),(631/2400),(203162498471/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨248000000000000000000,6,4096,(-1/4)⟩,(143/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1861204027829055,(175799999/5000000),(351600001/10000000),(234021723/100000000)⟩) (.leaf ⟨⟨340000000000000000000,6,4334,(-1/4)⟩,(285/4096),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,2342511407906443,(353899999/10000000),(353900001/10000000),(235546491/100000000)⟩)) (.split (.leaf ⟨⟨468000000000000000000,6,4585,(-1/4)⟩,(71/1024),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2977915636919269,(356299999/10000000),(356300001/10000000),(29585351/12500000)⟩) (.leaf ⟨⟨643000000000000000000,6,4852,(-1/4)⟩,(283/4096),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,3785672723162426,(358699999/10000000),(358700001/10000000),(47563879/20000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K12End13D3

namespace ClosedCusp.Tighter258.Signed.J8K14
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(631/2400),(79/300),(253313927013/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨241000000000000000000,6,4096,(-1/4)⟩,(279/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,2077621240915311,(352699999/10000000),(176350001/5000000),(227942657/100000000)⟩) (.leaf ⟨⟨331000000000000000000,6,4334,(-1/4)⟩,(139/2048),⟨67108864,4334,36043653/2000000,45054567/2500000,4187123/500000,(696028659/50000000)⟩,0,2641174237203278,(355099999/10000000),(355100001/10000000),(229072949/100000000)⟩)) (.split (.leaf ⟨⟨455000000000000000000,6,4585,(-1/4)⟩,(277/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,3357590504895458,(357499999/10000000),(357500001/10000000),(4604069/2000000)⟩) (.leaf ⟨⟨625000000000000000000,6,4852,(-1/4)⟩,(69/1024),⟨67108864,4852,36043653/2000000,45054567/2500000,84871461/10000000,(1407739857/100000000)⟩,0,4268334076475576,(359899999/10000000),(359900001/10000000),(57833539/25000000)⟩)))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K14

namespace ClosedCusp.Tighter258.Signed.J8K12End17D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(629/2400),(317/1200),(510366964477/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨228000000000000000000,6,4096,(-1/4)⟩,(295/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,1861204027829055,(175799999/5000000),(351600001/10000000),(122293209/50000000)⟩) (.leaf ⟨⟨430000000000000000000,6,4585,(-1/4)⟩,(293/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,2977915636919269,(356299999/10000000),(356300001/10000000),(49447083/20000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K12End17D2

namespace ClosedCusp.Tighter258.Signed.J8K18
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(317/1200),(319/1200),(1015339703021/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨203000000000000000000,6,4096,(-1/4)⟩,(279/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,2462614536063143,(354399999/10000000),(354400001/10000000),(894507/390625)⟩) (.leaf ⟨⟨384000000000000000000,6,4585,(-1/4)⟩,(277/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,3979768314199789,(359199999/10000000),(359200001/10000000),(46243521/20000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K18

namespace ClosedCusp.Tighter258.Signed.J8K24
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(319/1200),(643/2400),(2024865245913/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨177000000000000000000,6,4096,(-1/4)⟩,(267/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,3068606669794517,(178299999/5000000),(356600001/10000000),(54269939/25000000)⟩) (.leaf ⟨⟨333000000000000000000,6,4585,(-1/4)⟩,(265/4096),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,4959096689453320,(361399999/10000000),(361400001/10000000),(219277899/100000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K24

namespace ClosedCusp.Tighter258.Signed.J8K30
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(643/2400),(259167110833333333333333779401/962490880000000000000001664000),(251754786799/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨162000000000000000000,6,4096,(-1/4)⟩,(253/4096),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,4060164967142631,(359399999/10000000),(359400001/10000000),(202504439/100000000)⟩) (.leaf ⟨⟨304000000000000000000,6,4585,(-1/4)⟩,(125/2048),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,6627473131561529,(364299999/10000000),(364300001/10000000),(10215611/5000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job8 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J8K30

namespace ClosedCusp.Tighter258.Signed.J9K0
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(259167110833333333333333779401/962490880000000000000001664000),(13/48),(2009330116213/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨145000000000000000000,6,4096,(-1/4)⟩,(121/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,4860899995802051,(361199999/10000000),(361200001/10000000),(193407277/100000000)⟩) (.leaf ⟨⟨273000000000000000000,6,4585,(-1/4)⟩,(15/256),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,7934525906728737,(366099999/10000000),(366100001/10000000),(4879993/2500000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K0

namespace ClosedCusp.Tighter258.Signed.J9K6
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
def entry : AbelStep := ⟨(13/48),(131/480),(1002387060647/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.leaf ⟨⟨126000000000000000000,6,4096,(-1/4)⟩,(115/2048),⟨67108864,4096,36043653/2000000,45054567/2500000,4158883/500000,(1384051771/100000000)⟩,0,5996785676464821,(363299999/10000000),(363300001/10000000),(7324101/4000000)⟩) (.leaf ⟨⟨237000000000000000000,6,4585,(-1/4)⟩,(57/1024),⟨67108864,4585,36043653/2000000,45054567/2500000,21076363/2500000,(699965143/50000000)⟩,0,9788650527289636,(368199999/10000000),(368200001/10000000),(92437713/50000000)⟩))
private theorem checked : SignedAuxTree.verify S8SmallGram.check cert ActualS8Row258.row 265 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row258.row ActualS8Row258.job9 entry :=
  SignedAuxTree.treeJob S8SmallGram.check (fun h => S8SmallGram.sound pe h) pe cert _ _ _ 265 rfl rfl
    (S8RowBasis.geometry 46).1 (S8RowBasis.geometry 46).2 (by decide +kernel) (by decide +kernel) checked
#print axioms paid
end ClosedCusp.Tighter258.Signed.J9K6
