import S8.RealRows.ActualS8Row240
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle240

namespace ClosedCusp.Dyadic240PriceJ2K8End8D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(241/1200),(48410189166666666666666750319/240622720000000000000000416000),(630585339207/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨17200000000000000000,5,2292,(-7/2)⟩,(5111/32768),⟨4503599627370496,2288,0,0,0,(690374027627107/50000000000000)⟩,0,76457433646,(125299999/5000000),(250600001/10000000),(43650571/6250000)⟩) (.leaf ⟨⟨20900000000000000000,5,2368,(-7/2)⟩,(1279/8192),⟨9007199254740992,2358,0,0,0,(346685685082551/25000000000000)⟩,0,84498532137,(125799999/5000000),(251600001/10000000),(70208571/10000000)⟩)) (.split (.leaf ⟨⟨25500000000000000000,5,2445,(-7/2)⟩,(10229/65536),⟨9007199254740992,2442,0,0,0,(278734485972201/20000000000000)⟩,0,94323858410,(126349999/5000000),(252700001/10000000),(704920737/100000000)⟩) (.leaf ⟨⟨31100000000000000000,5,2525,(-7/2)⟩,(5119/32768),⟨9007199254740992,2522,0,0,0,(1397605190734493/100000000000000)⟩,0,104243985196,(126849999/5000000),(253700001/10000000),(88574689/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job2 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ2K8End8D2

namespace ClosedCusp.Dyadic240PriceJ3K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(48410189166666666666666750319/240622720000000000000000416000),(97/480),(2520153751459/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16200000000000000000,5,2292,(-7/2)⟩,(10157/65536),⟨4503599627370496,2288,0,0,0,(690374027627107/50000000000000)⟩,0,79577720706,(125499999/5000000),(251000001/10000000),(693700009/100000000)⟩) (.leaf ⟨⟨19800000000000000000,5,2368,(-7/2)⟩,(10155/65536),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,88830864521,(126049999/5000000),(252100001/10000000),(348265227/50000000)⟩)) (.split (.leaf ⟨⟨24100000000000000000,5,2445,(-7/2)⟩,(2541/16384),⟨9007199254740992,2442,0,0,0,(278734485972201/20000000000000)⟩,0,98173288097,(126549999/5000000),(253100001/10000000),(175049537/25000000)⟩) (.leaf ⟨⟨29400000000000000000,5,2525,(-7/2)⟩,(5081/32768),⟨9007199254740992,2522,0,0,0,(1397605190734493/100000000000000)⟩,0,109588688607,(127099999/5000000),(254200001/10000000),(35151419/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job3 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ3K0End3D2

namespace ClosedCusp.Dyadic240PriceJ3K8End9D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(61/300),(196261810833333333333333672401/962490880000000000000001664000),(623220956077/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14500000000000000000,5,2292,(-7/2)⟩,(4867/32768),⟨4503599627370496,2288,0,0,0,(690374027627107/50000000000000)⟩,0,104243985196,(126849999/5000000),(253700001/10000000),(41459147/6250000)⟩) (.leaf ⟨⟨17600000000000000000,5,2368,(-7/2)⟩,(9733/65536),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,116365274651,(127399999/5000000),(254800001/10000000),(666146953/100000000)⟩)) (.split (.leaf ⟨⟨21500000000000000000,5,2445,(-7/2)⟩,(609/4096),⟨9007199254740992,2442,0,0,0,(278734485972201/20000000000000)⟩,0,128603517418,(127899999/5000000),(255800001/10000000),(334879689/50000000)⟩) (.leaf ⟨⟨26200000000000000000,5,2525,(-7/2)⟩,(609/4096),⟨9007199254740992,2522,0,0,0,(1397605190734493/100000000000000)⟩,0,143557286278,(128449999/5000000),(256900001/10000000),(672559799/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job3 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ3K8End9D2

namespace ClosedCusp.Dyadic240PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(2488204730541/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13500000000000000000,5,2292,(-7/2)⟩,(9625/65536),⟨4503599627370496,2288,0,0,0,(690374027627107/50000000000000)⟩,0,111802526969,(127199999/5000000),(254400001/10000000),(40971469/6250000)⟩) (.leaf ⟨⟨16500000000000000000,5,2368,(-7/2)⟩,(9625/65536),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,124802709077,(127749999/5000000),(255500001/10000000),(658335689/100000000)⟩)) (.split (.leaf ⟨⟨20100000000000000000,5,2445,(-7/2)⟩,(1203/8192),⟨4503599627370496,2442,0,0,0,(696800480002627/50000000000000)⟩,0,139314527277,(128299999/5000000),(256600001/10000000),(661127813/100000000)⟩) (.leaf ⟨⟨24400000000000000000,5,2525,(-7/2)⟩,(9635/65536),⟨9007199254740992,2522,0,0,0,(1397605190734493/100000000000000)⟩,0,153966364012,(128799999/5000000),(257600001/10000000),(33236259/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K0End3D2

namespace ClosedCusp.Dyadic240PriceJ4K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(41/200),(33/160),(2475101776581/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16100000000000000000,5,2292,(-13/4)⟩,(2421/16384),⟨4503599627370496,2288,0,0,0,(690374027627107/50000000000000)⟩,0,128603517418,(127899999/5000000),(255800001/10000000),(32751173/5000000)⟩) (.leaf ⟨⟨19600000000000000000,5,2368,(-13/4)⟩,(9687/65536),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,143557286278,(128449999/5000000),(256900001/10000000),(328899507/50000000)⟩)) (.split (.leaf ⟨⟨23800000000000000000,5,2445,(-13/4)⟩,(9701/65536),⟨4503599627370496,2442,0,0,0,(696800480002627/50000000000000)⟩,0,158655337872,(128949999/5000000),(257900001/10000000),(330688513/50000000)⟩) (.leaf ⟨⟨29000000000000000000,5,2525,(-13/4)⟩,(9703/65536),⟨4503599627370496,2522,0,0,0,(279506208943401/20000000000000)⟩,0,177103474428,(129499999/5000000),(259000001/10000000),(332076209/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K4End7D2

namespace ClosedCusp.Dyadic240PriceJ4K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(2446310938189/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13700000000000000000,5,2292,(-13/4)⟩,(573/4096),⟨2251799813685248,2288,0,0,0,(172583567053401/12500000000000)⟩,0,175341265414,(129449999/5000000),(258900001/10000000),(124296189/20000000)⟩) (.leaf ⟨⟨16700000000000000000,5,2368,(-13/4)⟩,(9173/65536),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,195729609428,(129999999/5000000),(260000001/10000000),(624218439/100000000)⟩)) (.split (.leaf ⟨⟨20300000000000000000,5,2445,(-13/4)⟩,(9177/65536),⟨4503599627370496,2442,0,0,0,(696800480002627/50000000000000)⟩,0,218488670744,(130549999/5000000),(261100001/10000000),(19592371/3125000)⟩) (.leaf ⟨⟨24800000000000000000,5,2525,(-13/4)⟩,(1149/8192),⟨4503599627370496,2522,0,0,0,(279506208943401/20000000000000)⟩,0,241467324836,(131049999/5000000),(262100001/10000000),(630467687/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K12End15D2

namespace ClosedCusp.Dyadic240PriceJ4K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(21/100),(304068085859/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨12700000000000000000,5,2292,(-13/4)⟩,(4465/32768),⟨2251799813685248,2288,0,0,0,(172583567053401/12500000000000)⟩,0,205764881097,(130249999/5000000),(260500001/10000000),(604748611/100000000)⟩) (.leaf ⟨⟨15500000000000000000,5,2368,(-13/4)⟩,(2233/16384),⟨4503599627370496,2358,0,0,0,(1386675844208691/100000000000000)⟩,0,229690824439,(130799999/5000000),(261600001/10000000),(37966627/6250000)⟩)) (.split (.leaf ⟨⟨18800000000000000000,5,2445,(-13/4)⟩,(559/4096),⟨4503599627370496,2442,0,0,0,(696800480002627/50000000000000)⟩,0,253847619319,(131299999/5000000),(262600001/10000000),(61094367/10000000)⟩) (.leaf ⟨⟨22900000000000000000,5,2525,(-13/4)⟩,(4473/32768),⟨4503599627370496,2522,0,0,0,(279506208943401/20000000000000)⟩,0,283364530684,(131849999/5000000),(263700001/10000000),(153415271/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K16End19D2

namespace ClosedCusp.Dyadic240PriceJ4K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(21/100),(169/800),(1209625425923/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15100000000000000000,5,2292,(-3)⟩,(1129/8192),⟨2251799813685248,2288,0,0,0,(172583567053401/12500000000000)⟩,0,239064684809,(130999999/5000000),(262000001/10000000),(120615139/20000000)⟩) (.leaf ⟨⟨18400000000000000000,5,2368,(-3)⟩,(565/4096),⟨2251799813685248,2358,0,0,0,(1386591717942397/100000000000000)⟩,0,266862665074,(131549999/5000000),(263100001/10000000),(151443543/25000000)⟩)) (.split (.leaf ⟨⟨22300000000000000000,5,2445,(-3)⟩,(565/4096),⟨2251799813685248,2442,0,0,0,(1393511257982749/100000000000000)⟩,0,297892940846,(132099999/5000000),(264200001/10000000),(608472599/100000000)⟩) (.leaf ⟨⟨27200000000000000000,5,2525,(-3)⟩,(2261/16384),⟨4503599627370496,2522,0,0,0,(279506208943401/20000000000000)⟩,0,332531357211,(132649999/5000000),(265300001/10000000),(24446839/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K20End23D2

namespace ClosedCusp.Dyadic240PriceJ4K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(169/800),(17/80),(601426702179/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14000000000000000000,5,2292,(-3)⟩,(549/4096),⟨2251799813685248,2288,0,0,0,(172583567053401/12500000000000)⟩,0,280545006494,(131799999/5000000),(263600001/10000000),(18334511/3125000)⟩) (.leaf ⟨⟨17000000000000000000,5,2368,(-3)⟩,(549/4096),⟨2251799813685248,2358,0,0,0,(1386591717942397/100000000000000)⟩,0,313166238526,(132349999/5000000),(264700001/10000000),(589382117/100000000)⟩)) (.split (.leaf ⟨⟨20600000000000000000,5,2445,(-3)⟩,(2197/16384),⟨2251799813685248,2442,0,0,0,(1393511257982749/100000000000000)⟩,0,349580604475,(132899999/5000000),(265800001/10000000),(296029923/50000000)⟩) (.leaf ⟨⟨25100000000000000000,5,2525,(-3)⟩,(275/2048),⟨4503599627370496,2522,0,0,0,(279506208943401/20000000000000)⟩,0,390229162633,(133449999/5000000),(266900001/10000000),(29736877/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K24End27D2

namespace ClosedCusp.Dyadic240PriceJ4K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171/800),(43/200),(2380018931623/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15300000000000000000,5,2292,(-11/4)⟩,(541/4096),⟨1125899906842624,2288,0,0,0,(690284302217741/50000000000000)⟩,0,382502107499,(133349999/5000000),(266700001/10000000),(142275677/25000000)⟩) (.leaf ⟨⟨18600000000000000000,5,2368,(-11/4)⟩,(8661/65536),⟨2251799813685248,2358,0,0,0,(1386591717942397/100000000000000)⟩,0,426978714505,(133899999/5000000),(267800001/10000000),(571740327/100000000)⟩)) (.split (.leaf ⟨⟨17600000000000000000,5,2445,(-3)⟩,(519/4096),⟨2251799813685248,2442,0,0,0,(1393511257982749/100000000000000)⟩,0,476626975555,(134449999/5000000),(268900001/10000000),(1752477/312500)⟩) (.leaf ⟨⟨21400000000000000000,5,2525,(-3)⟩,(4155/32768),⟨2251799813685248,2522,0,0,0,(279487616996851/20000000000000)⟩,0,532048240601,(134999999/5000000),(270000001/10000000),(56342733/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K32End35D2

namespace ClosedCusp.Dyadic240PriceJ4K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/200),(173/800),(1183600354457/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14200000000000000000,5,2292,(-11/4)⟩,(263/2048),⟨1125899906842624,2288,0,0,0,(690284302217741/50000000000000)⟩,0,448870381327,(134149999/5000000),(268300001/10000000),(553361969/100000000)⟩) (.leaf ⟨⟨17200000000000000000,5,2368,(-11/4)⟩,(8417/65536),⟨1125899906842624,2358,0,0,0,(346621544858343/25000000000000)⟩,0,501064163154,(134699999/5000000),(269400001/10000000),(555977679/100000000)⟩)) (.split (.leaf ⟨⟨26900000000000000000,5,2445,(-5/2)⟩,(549/4096),⟨2251799813685248,2442,0,0,0,(1393511257982749/100000000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(572121637/100000000)⟩) (.leaf ⟨⟨25400000000000000000,5,2525,(-11/4)⟩,(527/4096),⟨2251799813685248,2522,0,0,0,(279487616996851/20000000000000)⟩,0,624364394238,(135799999/5000000),(271600001/10000000),(561209139/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K36End39D2

namespace ClosedCusp.Dyadic240PriceJ4K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(173/800),(87/400),(1177432127233/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨16900000000000000000,5,2292,(-5/2)⟩,(267/2048),⟨1125899906842624,2288,0,0,0,(690284302217741/50000000000000)⟩,0,521512979573,(134899999/5000000),(269800001/10000000),(137982957/25000000)⟩) (.leaf ⟨⟨20500000000000000000,5,2368,(-5/2)⟩,(267/2048),⟨1125899906842624,2358,0,0,0,(346621544858343/25000000000000)⟩,0,588004242526,(135499999/5000000),(271000001/10000000),(553820413/100000000)⟩)) (.split (.leaf ⟨⟨24900000000000000000,5,2445,(-5/2)⟩,(267/2048),⟨1125899906842624,2442,0,0,0,(1393398945909189/100000000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(17388039/3125000)⟩) (.leaf ⟨⟨23500000000000000000,5,2525,(-11/4)⟩,(1/8),⟨2251799813685248,2522,0,0,0,(279487616996851/20000000000000)⟩,0,732698404098,(136599999/5000000),(273200001/10000000),(272837871/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K40End43D2

namespace ClosedCusp.Dyadic240PriceJ4K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/400),(7/32),(2342724870553/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20000000000000000000,5,2292,(-9/4)⟩,(271/2048),⟨1125899906842624,2288,0,0,0,(690284302217741/50000000000000)⟩,0,612001150892,(135699999/5000000),(271400001/10000000),(549812243/100000000)⟩) (.leaf ⟨⟨18900000000000000000,5,2368,(-5/2)⟩,(65/512),⟨1125899906842624,2358,0,0,0,(346621544858343/25000000000000)⟩,0,683163463836,(136249999/5000000),(272500001/10000000),(134776331/25000000)⟩)) (.split (.leaf ⟨⟨29500000000000000000,5,2445,(-9/4)⟩,(271/2048),⟨1125899906842624,2442,0,0,0,(1393398945909189/100000000000000)⟩,0,770264654589,(136849999/5000000),(273700001/10000000),(138565953/25000000)⟩) (.leaf ⟨⟨35800000000000000000,5,2525,(-9/4)⟩,(271/2048),⟨1125899906842624,2522,0,0,0,(279464364135717/20000000000000)⟩,0,859829542368,(137399999/5000000),(274800001/10000000),(556841843/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K44End47D2

namespace ClosedCusp.Dyadic240PriceJ4K52End55D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(177/800),(1159193948749/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨22000000000000000000,5,2292,(-2)⟩,(67/512),⟨562949953421312,2288,0,0,0,(690221669981977/50000000000000)⟩,0,834417739004,(137249999/5000000),(274500001/10000000),(533155727/100000000)⟩) (.leaf ⟨⟨26700000000000000000,5,2368,(-2)⟩,(535/4096),⟨562949953421312,2358,0,0,0,(277270822817527/20000000000000)⟩,0,940803373629,(137849999/5000000),(275700001/10000000),(66875563/12500000)⟩)) (.split (.leaf ⟨⟨32400000000000000000,5,2445,(-2)⟩,(535/4096),⟨1125899906842624,2442,0,0,0,(1393398945909189/100000000000000)⟩,0,1050198174596,(138399999/5000000),(276800001/10000000),(537541691/100000000)⟩) (.leaf ⟨⟨50400000000000000000,5,2525,(-7/4)⟩,(557/4096),⟨1125899906842624,2522,0,0,0,(279464364135717/20000000000000)⟩,0,1172313191937,(138949999/5000000),(277900001/10000000),(553261969/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K52End55D2

namespace ClosedCusp.Dyadic240PriceJ4K56End59D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(2306425543889/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨26200000000000000000,5,2292,(-7/4)⟩,(17/128),⟨562949953421312,2288,0,0,0,(690221669981977/50000000000000)⟩,0,979198287670,(138049999/5000000),(276100001/10000000),(531152197/100000000)⟩) (.leaf ⟨⟨31700000000000000000,5,2368,(-7/4)⟩,(17/128),⟨562949953421312,2358,0,0,0,(277270822817527/20000000000000)⟩,0,1093057575156,(138599999/5000000),(277200001/10000000),(533670963/100000000)⟩)) (.split (.leaf ⟨⟨49400000000000000000,5,2445,(-3/2)⟩,(565/4096),⟨562949953421312,2442,0,0,0,(1393258676312903/100000000000000)⟩,0,1232418974584,(139199999/5000000),(278400001/10000000),(274315051/50000000)⟩) (.leaf ⟨⟨46600000000000000000,5,2525,(-7/4)⟩,(17/128),⟨1125899906842624,2522,0,0,0,(279464364135717/20000000000000)⟩,0,1375722274946,(139749999/5000000),(279500001/10000000),(134505773/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K56End59D2

namespace ClosedCusp.Dyadic240PriceJ4K60End61D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(572974724283/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨32600000000000000000,5,2292,(-3/2)⟩,(551/4096),⟨281474976710656,2288,0,0,0,(276057344748429/20000000000000)⟩,0,1137666101035,(138799999/5000000),(277600001/10000000),(52985123/10000000)⟩) (.leaf ⟨⟨39500000000000000000,5,2368,(-3/2)⟩,(275/2048),⟨562949953421312,2358,0,0,0,(277270822817527/20000000000000)⟩,0,1282714947066,(139399999/5000000),(278800001/10000000),(531669631/100000000)⟩)) (.split (.leaf ⟨⟨47900000000000000000,5,2445,(-3/2)⟩,(4401/32768),⟨562949953421312,2442,0,0,0,(1393258676312903/100000000000000)⟩,0,1431866566060,(139949999/5000000),(279900001/10000000),(267084941/50000000)⟩) (.leaf ⟨⟨45200000000000000000,5,2525,(-7/4)⟩,(2113/16384),⟨562949953421312,2522,0,0,0,(69858838499441/5000000000000)⟩,0,1614425045114,(140549999/5000000),(281100001/10000000),(104609313/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ4K60End61D2

namespace ClosedCusp.Dyadic240PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(457961810479/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨38900000000000000000,5,2292,(-5/4)⟩,(567/4096),⟨281474976710656,2288,0,0,0,(276057344748429/20000000000000)⟩,0,1208015443845,(139099999/5000000),(278200001/10000000),(537247399/100000000)⟩) (.leaf ⟨⟨36700000000000000000,5,2368,(-3/2)⟩,(545/4096),⟨562949953421312,2358,0,0,0,(277270822817527/20000000000000)⟩,0,1362033609595,(139699999/5000000),(279400001/10000000),(263024853/50000000)⟩)) (.split (.leaf ⟨⟨44400000000000000000,5,2445,(-3/2)⟩,(545/4096),⟨562949953421312,2442,0,0,0,(1393258676312903/100000000000000)⟩,0,1520408249619,(140249999/5000000),(280500001/10000000),(132135363/25000000)⟩) (.leaf ⟨⟨41900000000000000000,5,2525,(-7/4)⟩,(523/4096),⟨562949953421312,2522,0,0,0,(69858838499441/5000000000000)⟩,0,1714255514561,(140849999/5000000),(281700001/10000000),(258742297/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K0End3D2

namespace ClosedCusp.Dyadic240PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(227928996653/100000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨28000000000000000000,5,2292,(-3/2)⟩,(533/4096),⟨281474976710656,2288,0,0,0,(276057344748429/20000000000000)⟩,0,1403513708404,(139849999/5000000),(279700001/10000000),(510316573/100000000)⟩) (.leaf ⟨⟨43600000000000000000,5,2368,(-5/4)⟩,(277/2048),⟨281474976710656,2358,0,0,0,(277237853842981/20000000000000)⟩,0,1582457287374,(140449999/5000000),(280900001/10000000),(32809493/6250000)⟩)) (.split (.leaf ⟨⟨52800000000000000000,5,2445,(-5/4)⟩,(277/2048),⟨562949953421312,2442,0,0,0,(1393258676312903/100000000000000)⟩,0,1766462367334,(140999999/5000000),(282000001/10000000),(527426253/100000000)⟩) (.leaf ⟨⟨49800000000000000000,5,2525,(-3/2)⟩,(133/1024),⟨562949953421312,2522,0,0,0,(69858838499441/5000000000000)⟩,0,1991680757602,(141599999/5000000),(283200001/10000000),(258197899/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K4End7D2

namespace ClosedCusp.Dyadic240PriceJ5K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(17/75),(2268164051899/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨42700000000000000000,5,2292,(-1)⟩,(563/4096),⟨281474976710656,2288,0,0,0,(276057344748429/20000000000000)⟩,0,1647038594398,(140649999/5000000),(281300001/10000000),(260614501/50000000)⟩) (.leaf ⟨⟨40300000000000000000,5,2368,(-5/4)⟩,(271/2048),⟨281474976710656,2358,0,0,0,(277237853842981/20000000000000)⟩,0,1838553064126,(141199999/5000000),(282400001/10000000),(255448547/50000000)⟩)) (.split (.leaf ⟨⟨48800000000000000000,5,2445,(-5/4)⟩,(541/4096),⟨281474976710656,2442,0,0,0,(1393083919325117/100000000000000)⟩,0,2072962791264,(141799999/5000000),(283600001/10000000),(512686557/100000000)⟩) (.leaf ⟨⟨59100000000000000000,5,2525,(-5/4)⟩,(541/4096),⟨562949953421312,2522,0,0,0,(69858838499441/5000000000000)⟩,0,2337259020592,(142399999/5000000),(284800001/10000000),(64309511/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K8End11D2

namespace ClosedCusp.Dyadic240PriceJ5K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/75),(547/2400),(1128311251611/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨39500000000000000000,5,2292,(-1)⟩,(549/4096),⟨281474976710656,2288,0,0,0,(276057344748429/20000000000000)⟩,0,1913585838067,(141399999/5000000),(282800001/10000000),(507252163/100000000)⟩) (.leaf ⟨⟨37200000000000000000,5,2368,(-5/4)⟩,(527/4096),⟨281474976710656,2358,0,0,0,(277237853842981/20000000000000)⟩,0,2157562007648,(141999999/5000000),(284000001/10000000),(124106011/25000000)⟩)) (.split (.leaf ⟨⟨57900000000000000000,5,2445,(-1)⟩,(137/1024),⟨281474976710656,2442,0,0,0,(1393083919325117/100000000000000)⟩,0,2432644370710,(142599999/5000000),(285200001/10000000),(127700271/25000000)⟩) (.leaf ⟨⟨70100000000000000000,5,2525,(-1)⟩,(547/4096),⟨281474976710656,2522,0,0,0,(1396996243443289/100000000000000)⟩,0,2742798868988,(143199999/5000000),(286400001/10000000),(512575643/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K12End15D2

namespace ClosedCusp.Dyadic240PriceJ5K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(547/2400),(11/48),(449075196117/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨36500000000000000000,5,2292,(-1)⟩,(535/4096),⟨140737488355328,2288,0,0,0,(1380091387660261/100000000000000)⟩,0,2245613783548,(142199999/5000000),(284400001/10000000),(246429521/50000000)⟩) (.leaf ⟨⟨44200000000000000000,5,2368,(-1)⟩,(535/4096),⟨281474976710656,2358,0,0,0,(277237853842981/20000000000000)⟩,0,2531922470814,(142799999/5000000),(285600001/10000000),(494622521/100000000)⟩)) (.split (.leaf ⟨⟨53500000000000000000,5,2445,(-1)⟩,(267/2048),⟨281474976710656,2442,0,0,0,(1393083919325117/100000000000000)⟩,0,2854734614285,(143399999/5000000),(286800001/10000000),(31024127/6250000)⟩) (.leaf ⟨⟨64700000000000000000,5,2525,(-1)⟩,(267/2048),⟨281474976710656,2522,0,0,0,(1396996243443289/100000000000000)⟩,0,3186677646907,(143949999/5000000),(287900001/10000000),(99759251/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K16End19D2

namespace ClosedCusp.Dyadic240PriceJ5K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(553/2400),(139/600),(2224546628483/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨40200000000000000000,5,2292,(-3/4)⟩,(133/1024),⟨140737488355328,2288,0,0,0,(1380091387660261/100000000000000)⟩,0,3061726229131,(143749999/5000000),(287500001/10000000),(119412149/25000000)⟩) (.leaf ⟨⟨48600000000000000000,5,2368,(-3/4)⟩,(133/1024),⟨140737488355328,2358,0,0,0,(1385984000062311/100000000000000)⟩,0,3452086683743,(144349999/5000000),(288700001/10000000),(95877077/20000000)⟩)) (.split (.leaf ⟨⟨58700000000000000000,5,2445,(-3/4)⟩,(531/4096),⟨281474976710656,2442,0,0,0,(1393083919325117/100000000000000)⟩,0,3892216867299,(144949999/5000000),(289900001/10000000),(19244887/4000000)⟩) (.leaf ⟨⟨71000000000000000000,5,2525,(-3/4)⟩,(531/4096),⟨281474976710656,2522,0,0,0,(1396996243443289/100000000000000)⟩,0,4388462263544,(145549999/5000000),(291100001/10000000),(482858969/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K24End27D2

namespace ClosedCusp.Dyadic240PriceJ5K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(559/2400),(442764034661/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨37100000000000000000,5,2292,(-3/4)⟩,(259/2048),⟨140737488355328,2288,0,0,0,(1380091387660261/100000000000000)⟩,0,3592969013886,(144549999/5000000),(289100001/10000000),(463810721/100000000)⟩) (.leaf ⟨⟨44900000000000000000,5,2368,(-3/4)⟩,(259/2048),⟨140737488355328,2358,0,0,0,(1385984000062311/100000000000000)⟩,0,4051061250979,(145149999/5000000),(290300001/10000000),(232767711/50000000)⟩)) (.split (.leaf ⟨⟨54300000000000000000,5,2445,(-3/4)⟩,(517/4096),⟨140737488355328,2442,0,0,0,(1392866699129399/100000000000000)⟩,0,4567558806034,(145749999/5000000),(291500001/10000000),(467260101/100000000)⟩) (.leaf ⟨⟨65600000000000000000,5,2525,(-3/4)⟩,(517/4096),⟨281474976710656,2522,0,0,0,(1396996243443289/100000000000000)⟩,0,5149908173207,(146349999/5000000),(292700001/10000000),(468984759/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K28End31D2

namespace ClosedCusp.Dyadic240PriceJ5K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(559/2400),(281/1200),(44078272943/20000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨34300000000000000000,5,2292,(-3/4)⟩,(505/4096),⟨140737488355328,2288,0,0,0,(1380091387660261/100000000000000)⟩,0,4174434433394,(145299999/5000000),(290600001/10000000),(450827723/100000000)⟩) (.leaf ⟨⟨41500000000000000000,5,2368,(-3/4)⟩,(505/4096),⟨140737488355328,2358,0,0,0,(1385984000062311/100000000000000)⟩,0,4706661680777,(145899999/5000000),(291800001/10000000),(452539657/100000000)⟩)) (.split (.leaf ⟨⟨50200000000000000000,5,2445,(-3/4)⟩,(63/512),⟨140737488355328,2442,0,0,0,(1392866699129399/100000000000000)⟩,0,5360079912775,(146549999/5000000),(293100001/10000000),(28352667/6250000)⟩) (.leaf ⟨⟨60600000000000000000,5,2525,(-3/4)⟩,(63/512),⟨281474976710656,2522,0,0,0,(1396996243443289/100000000000000)⟩,0,6043473225868,(147149999/5000000),(294300001/10000000),(455354647/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle240.bank) cert ActualS8Row240.row 244 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row240.row ActualS8Row240.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle240.bank) (BucketOracle.proves DyadicOracle240.sound pe) pe cert _ _ _ 244 rfl rfl (S8RowBasis.geometry 41).1 (S8RowBasis.geometry 41).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic240PriceJ5K32End35D2
