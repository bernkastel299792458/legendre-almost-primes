import S8.RealRows.ActualS8Row237
import S8.IndependentCutTree
import S8.RealRows.DyadicOracle237

namespace ClosedCusp.Dyadic237PriceJ4K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(196261810833333333333333672401/962490880000000000000001664000),(41/200),(2485437409377/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨9650000000000000000,5,2081,(-13/4)⟩,(9853/65536),⟨2251799813685248,2070,0,0,0,(681542905687667/50000000000000)⟩,0,81185297301,(125599999/5000000),(251200001/10000000),(82283977/12500000)⟩) (.leaf ⟨⟨11100000000000000000,5,2132,(-13/4)⟩,(4929/32768),⟨2251799813685248,2132,0,0,0,(1368915063012153/100000000000000)⟩,0,87946982651,(125999999/5000000),(252000001/10000000),(660568787/100000000)⟩)) (.split (.leaf ⟨⟨12900000000000000000,5,2184,(-13/4)⟩,(4931/32768),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,95271828947,(126399999/5000000),(252800001/10000000),(662865743/100000000)⟩) (.leaf ⟨⟨15000000000000000000,5,2238,(-13/4)⟩,(9867/65536),⟨4503599627370496,2238,0,0,0,(687945133363837/50000000000000)⟩,0,103206740212,(126799999/5000000),(253600001/10000000),(133032537/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K0End3D2

namespace ClosedCusp.Dyadic237PriceJ4K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(41/200),(33/160),(2472553709031/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨8940000000000000000,5,2081,(-13/4)⟩,(9617/65536),⟨2251799813685248,2070,0,0,0,(681542905687667/50000000000000)⟩,0,93385320337,(126299999/5000000),(252600001/10000000),(642998723/100000000)⟩) (.leaf ⟨⟨10300000000000000000,5,2132,(-13/4)⟩,(4811/32768),⟨2251799813685248,2132,0,0,0,(1368915063012153/100000000000000)⟩,0,101163109832,(126699999/5000000),(253400001/10000000),(161320143/25000000)⟩)) (.split (.leaf ⟨⟨12000000000000000000,5,2184,(-13/4)⟩,(2407/16384),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,109588688607,(127099999/5000000),(254200001/10000000),(647562419/100000000)⟩) (.leaf ⟨⟨13900000000000000000,5,2238,(-13/4)⟩,(9633/65536),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,118716009132,(127499999/5000000),(255000001/10000000),(81230533/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K4End7D2

namespace ClosedCusp.Dyadic237PriceJ4K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(33/160),(83/400),(1229122651621/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨8280000000000000000,5,2081,(-13/4)⟩,(4681/32768),⟨2251799813685248,2070,0,0,0,(681542905687667/50000000000000)⟩,0,108498262936,(127049999/5000000),(254100001/10000000),(626594117/100000000)⟩) (.leaf ⟨⟨9590000000000000000,5,2132,(-13/4)⟩,(1171/8192),⟨2251799813685248,2132,0,0,0,(1368915063012153/100000000000000)⟩,0,117534765104,(127449999/5000000),(254900001/10000000),(628858333/100000000)⟩)) (.split (.leaf ⟨⟨11100000000000000000,5,2184,(-13/4)⟩,(293/2048),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,127323891040,(127849999/5000000),(255700001/10000000),(315561281/50000000)⟩) (.leaf ⟨⟨12800000000000000000,5,2238,(-13/4)⟩,(9379/65536),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,137928324569,(128249999/5000000),(256500001/10000000),(126677361/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K8End11D2

namespace ClosedCusp.Dyadic237PriceJ4K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(83/400),(167/800),(305486052153/125000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7660000000000000000,5,2081,(-13/4)⟩,(9111/65536),⟨2251799813685248,2070,0,0,0,(681542905687667/50000000000000)⟩,0,127323891040,(127849999/5000000),(255700001/10000000),(12193741/2000000)⟩) (.leaf ⟨⟨8870000000000000000,5,2132,(-13/4)⟩,(4557/32768),⟨2251799813685248,2132,0,0,0,(1368915063012153/100000000000000)⟩,0,137928324569,(128249999/5000000),(256500001/10000000),(76491621/12500000)⟩)) (.split (.leaf ⟨⟨10200000000000000000,5,2184,(-13/4)⟩,(285/2048),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,149415970272,(128649999/5000000),(257300001/10000000),(15354473/2500000)⟩) (.leaf ⟨⟨11900000000000000000,5,2238,(-13/4)⟩,(9121/65536),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,161860388300,(129049999/5000000),(258100001/10000000),(123284981/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K12End15D2

namespace ClosedCusp.Dyadic237PriceJ4K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(167/800),(21/100),(24306263367/10000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨9110000000000000000,5,2081,(-3)⟩,(9221/65536),⟨1125899906842624,2070,0,0,0,(1363001496375439/100000000000000)⟩,0,147929256527,(128599999/5000000),(257200001/10000000),(608015249/100000000)⟩) (.leaf ⟨⟨8210000000000000000,5,2132,(-13/4)⟩,(8889/65536),⟨2251799813685248,2132,0,0,0,(1368915063012153/100000000000000)⟩,0,160249850527,(128999999/5000000),(258000001/10000000),(7450729/1250000)⟩)) (.split (.leaf ⟨⟨12200000000000000000,5,2184,(-3)⟩,(577/4096),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,173596590673,(129399999/5000000),(258800001/10000000),(153119203/25000000)⟩) (.leaf ⟨⟨11000000000000000000,5,2238,(-13/4)⟩,(4443/32768),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,189944925253,(129849999/5000000),(259700001/10000000),(599755373/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K16End19D2

namespace ClosedCusp.Dyadic237PriceJ4K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(21/100),(169/800),(604171615261/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨8430000000000000000,5,2081,(-3)⟩,(8963/65536),⟨1125899906842624,2070,0,0,0,(1363001496375439/100000000000000)⟩,0,173596590673,(129399999/5000000),(258800001/10000000),(18483621/3125000)⟩) (.leaf ⟨⟨9760000000000000000,5,2132,(-3)⟩,(561/4096),⟨1125899906842624,2132,0,0,0,(1368825738922077/100000000000000)⟩,0,188054941668,(129799999/5000000),(259600001/10000000),(296843949/50000000)⟩)) (.split (.leaf ⟨⟨11300000000000000000,5,2184,(-3)⟩,(561/4096),⟨2251799813685248,2180,0,0,0,(1372724182767513/100000000000000)⟩,0,203717486322,(130199999/5000000),(260400001/10000000),(595899983/100000000)⟩) (.leaf ⟨⟨13000000000000000000,5,2238,(-3)⟩,(8981/65536),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,220684518391,(130599999/5000000),(261200001/10000000),(4784897/800000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K20End23D2

namespace ClosedCusp.Dyadic237PriceJ4K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(169/800),(17/80),(1201797339983/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7810000000000000000,5,2081,(-3)⟩,(545/4096),⟨1125899906842624,2070,0,0,0,(1363001496375439/100000000000000)⟩,0,201690463464,(130149999/5000000),(260300001/10000000),(575964121/100000000)⟩) (.leaf ⟨⟨9040000000000000000,5,2132,(-3)⟩,(4363/32768),⟨1125899906842624,2132,0,0,0,(1368825738922077/100000000000000)⟩,0,218488670744,(130549999/5000000),(261100001/10000000),(578157239/100000000)⟩)) (.split (.leaf ⟨⟨10400000000000000000,5,2184,(-3)⟩,(273/2048),⟨1125899906842624,2180,0,0,0,(1372631495642357/100000000000000)⟩,0,236685951451,(130949999/5000000),(261900001/10000000),(14508761/2500000)⟩) (.leaf ⟨⟨12100000000000000000,5,2238,(-3)⟩,(273/2048),⟨2251799813685248,2238,0,0,0,(42994200344919/3125000000000)⟩,0,258975681392,(131399999/5000000),(262800001/10000000),(14545083/2500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K24End27D2

namespace ClosedCusp.Dyadic237PriceJ4K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/80),(171/800),(2390795703723/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨7230000000000000000,5,2081,(-3)⟩,(265/2048),⟨1125899906842624,2070,0,0,0,(1363001496375439/100000000000000)⟩,0,234330886885,(130899999/5000000),(261800001/10000000),(280355001/50000000)⟩) (.leaf ⟨⟨8360000000000000000,5,2132,(-3)⟩,(265/2048),⟨1125899906842624,2132,0,0,0,(1368825738922077/100000000000000)⟩,0,256398830307,(131349999/5000000),(262700001/10000000),(562157127/100000000)⟩)) (.split (.leaf ⟨⟨9680000000000000000,5,2184,(-3)⟩,(4241/32768),⟨1125899906842624,2180,0,0,0,(1372631495642357/100000000000000)⟩,0,277753537039,(131749999/5000000),(263500001/10000000),(112866149/20000000)⟩) (.leaf ⟨⟨11200000000000000000,5,2238,(-3)⟩,(531/4096),⟨1125899906842624,2238,0,0,0,(687859471488943/50000000000000)⟩,0,300886814675,(132149999/5000000),(264300001/10000000),(566504473/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K28End31D2

namespace ClosedCusp.Dyadic237PriceJ4K32End35D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(171/800),(43/200),(148608943921/62500000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨11000000000000000000,5,2081,(-5/2)⟩,(8965/65536),⟨562949953421312,2070,0,0,0,(85180951794703/6250000000000)⟩,0,274989843169,(263399999/10000000),(263400001/10000000),(572223859/100000000)⟩) (.leaf ⟨⟨9940000000000000000,5,2132,(-11/4)⟩,(269/2048),⟨1125899906842624,2132,0,0,0,(1368825738922077/100000000000000)⟩,0,297892940846,(132099999/5000000),(264200001/10000000),(17521841/3125000)⟩)) (.split (.leaf ⟨⟨11500000000000000000,5,2184,(-11/4)⟩,(2153/16384),⟨1125899906842624,2180,0,0,0,(1372631495642357/100000000000000)⟩,0,322703570371,(132499999/5000000),(265000001/10000000),(562857603/100000000)⟩) (.leaf ⟨⟨13300000000000000000,5,2238,(-11/4)⟩,(269/2048),⟨1125899906842624,2238,0,0,0,(687859471488943/50000000000000)⟩,0,353093947959,(132949999/5000000),(265900001/10000000),(564293059/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K32End35D2

namespace ClosedCusp.Dyadic237PriceJ4K36End39D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(43/200),(173/800),(118261193969/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨10200000000000000000,5,2081,(-5/2)⟩,(273/2048),⟨562949953421312,2070,0,0,0,(85180951794703/6250000000000)⟩,0,319492616196,(132449999/5000000),(264900001/10000000),(27855667/5000000)⟩) (.leaf ⟨⟨11800000000000000000,5,2132,(-5/2)⟩,(273/2048),⟨562949953421312,2132,0,0,0,(684356684597369/50000000000000)⟩,0,349580604475,(132899999/5000000),(265800001/10000000),(111707523/20000000)⟩)) (.split (.leaf ⟨⟨10600000000000000000,5,2184,(-11/4)⟩,(523/4096),⟨1125899906842624,2180,0,0,0,(1372631495642357/100000000000000)⟩,0,378696147938,(133299999/5000000),(266600001/10000000),(13679641/2500000)⟩) (.leaf ⟨⟨15800000000000000000,5,2238,(-5/2)⟩,(273/2048),⟨1125899906842624,2238,0,0,0,(687859471488943/50000000000000)⟩,0,410236639640,(133699999/5000000),(267400001/10000000),(281412373/50000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K36End39D2

namespace ClosedCusp.Dyadic237PriceJ4K40End43D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(173/800),(87/400),(588160480619/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨9460000000000000000,5,2081,(-5/2)⟩,(531/4096),⟨562949953421312,2070,0,0,0,(85180951794703/6250000000000)⟩,0,374928058307,(133249999/5000000),(266500001/10000000),(67693443/12500000)⟩) (.leaf ⟨⟨10900000000000000000,5,2132,(-5/2)⟩,(531/4096),⟨562949953421312,2132,0,0,0,(684356684597369/50000000000000)⟩,0,406154716873,(133649999/5000000),(267300001/10000000),(543671367/100000000)⟩)) (.split (.leaf ⟨⟨16200000000000000000,5,2184,(-9/4)⟩,(277/2048),⟨562949953421312,2180,0,0,0,(1372515033895119/100000000000000)⟩,0,439982152264,(134049999/5000000),(268100001/10000000),(559243803/100000000)⟩) (.leaf ⟨⟨14600000000000000000,5,2238,(-5/2)⟩,(531/4096),⟨1125899906842624,2238,0,0,0,(687859471488943/50000000000000)⟩,0,481417156296,(134499999/5000000),(269000001/10000000),(68401591/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K40End43D2

namespace ClosedCusp.Dyadic237PriceJ4K44End47D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(87/400),(7/32),(2340737325169/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14400000000000000000,5,2081,(-2)⟩,(281/2048),⟨562949953421312,2070,0,0,0,(85180951794703/6250000000000)⟩,0,435604256701,(133999999/5000000),(268000001/10000000),(110718913/20000000)⟩) (.leaf ⟨⟨13000000000000000000,5,2132,(-9/4)⟩,(135/1024),⟨562949953421312,2132,0,0,0,(684356684597369/50000000000000)⟩,0,471884457909,(134399999/5000000),(268800001/10000000),(542311221/100000000)⟩)) (.split (.leaf ⟨⟨15000000000000000000,5,2184,(-9/4)⟩,(135/1024),⟨562949953421312,2180,0,0,0,(1372515033895119/100000000000000)⟩,0,516323838724,(134849999/5000000),(269700001/10000000),(543717231/100000000)⟩) (.leaf ⟨⟨13500000000000000000,5,2238,(-5/2)⟩,(517/4096),⟨1125899906842624,2238,0,0,0,(687859471488943/50000000000000)⟩,0,559326937222,(135249999/5000000),(270500001/10000000),(66570893/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K44End47D2

namespace ClosedCusp.Dyadic237PriceJ4K48End51D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(7/32),(11/50),(1164099306803/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨13300000000000000000,5,2081,(-2)⟩,(547/4096),⟨281474976710656,2070,0,0,0,(681380832057951/50000000000000)⟩,0,506099941714,(134749999/5000000),(269500001/10000000),(134717947/25000000)⟩) (.leaf ⟨⟨15400000000000000000,5,2132,(-2)⟩,(547/4096),⟨562949953421312,2132,0,0,0,(684356684597369/50000000000000)⟩,0,553761541208,(135199999/5000000),(270400001/10000000),(270133217/50000000)⟩)) (.split (.leaf ⟨⟨17800000000000000000,5,2184,(-2)⟩,(547/4096),⟨562949953421312,2180,0,0,0,(1372515033895119/100000000000000)⟩,0,599882716166,(135599999/5000000),(271200001/10000000),(542360659/100000000)⟩) (.leaf ⟨⟨20600000000000000000,5,2238,(-2)⟩,(547/4096),⟨562949953421312,2238,0,0,0,(42987471885101/3125000000000)⟩,0,656376241269,(136049999/5000000),(272100001/10000000),(67969401/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K48End51D2

namespace ClosedCusp.Dyadic237PriceJ4K52End55D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/50),(177/800),(579052795089/250000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨15900000000000000000,5,2081,(-7/4)⟩,(555/4096),⟨281474976710656,2070,0,0,0,(681380832057951/50000000000000)⟩,0,593913783410,(135549999/5000000),(271100001/10000000),(53685993/10000000)⟩) (.leaf ⟨⟨14300000000000000000,5,2132,(-2)⟩,(533/4096),⟨562949953421312,2132,0,0,0,(684356684597369/50000000000000)⟩,0,643379120881,(135949999/5000000),(271900001/10000000),(525781153/100000000)⟩)) (.split (.leaf ⟨⟨21200000000000000000,5,2184,(-7/4)⟩,(555/4096),⟨281474976710656,2180,0,0,0,(1372369086280381/100000000000000)⟩,0,703968888741,(136399999/5000000),(272800001/10000000),(540322611/100000000)⟩) (.leaf ⟨⟨19000000000000000000,5,2238,(-2)⟩,(533/4096),⟨562949953421312,2238,0,0,0,(42987471885101/3125000000000)⟩,0,770264654589,(136849999/5000000),(273700001/10000000),(132138997/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K52End55D2

namespace ClosedCusp.Dyadic237PriceJ4K56End59D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(177/800),(89/400),(115230602251/50000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨14700000000000000000,5,2081,(-7/4)⟩,(271/2048),⟨281474976710656,2070,0,0,0,(681380832057951/50000000000000)⟩,0,690029370794,(136299999/5000000),(272600001/10000000),(104490723/20000000)⟩) (.leaf ⟨⟨17000000000000000000,5,2132,(-7/4)⟩,(271/2048),⟨281474976710656,2132,0,0,0,(85535774276429/6250000000000)⟩,0,755012392524,(136749999/5000000),(273500001/10000000),(261914823/50000000)⟩)) (.split (.leaf ⟨⟨19600000000000000000,5,2184,(-7/4)⟩,(271/2048),⟨281474976710656,2180,0,0,0,(1372369086280381/100000000000000)⟩,0,817895160755,(137149999/5000000),(274300001/10000000),(525889239/100000000)⟩) (.leaf ⟨⟨17600000000000000000,5,2238,(-2)⟩,(519/4096),⟨562949953421312,2238,0,0,0,(42987471885101/3125000000000)⟩,0,894919851665,(137599999/5000000),(275200001/10000000),(20571873/4000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K56End59D2

namespace ClosedCusp.Dyadic237PriceJ4K60End61D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(89/400),(17884099166666666666666697523/80207573333333333333333472000),(2289704402971/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨23500000000000000000,5,2081,(-5/4)⟩,(9121/65536),⟨140737488355328,2070,0,0,0,(1362594217603313/100000000000000)⟩,0,809756967930,(137099999/5000000),(274200001/10000000),(8337327/1562500)⟩) (.leaf ⟨⟨27200000000000000000,5,2132,(-5/4)⟩,(2281/16384),⟨281474976710656,2132,0,0,0,(85535774276429/6250000000000)⟩,0,877199251318,(137499999/5000000),(275000001/10000000),(535639033/100000000)⟩)) (.split (.leaf ⟨⟨24400000000000000000,5,2184,(-3/2)⟩,(549/4096),⟨281474976710656,2180,0,0,0,(1372369086280381/100000000000000)⟩,0,959808862478,(137949999/5000000),(275900001/10000000),(523943431/100000000)⟩) (.leaf ⟨⟨28200000000000000000,5,2238,(-3/2)⟩,(137/1024),⟨281474976710656,2238,0,0,0,(137544905265839/10000000000000)⟩,0,1050198174596,(138399999/5000000),(276800001/10000000),(525308083/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job4 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ4K60End61D2

namespace ClosedCusp.Dyadic237PriceJ5K0End3D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17884099166666666666666697523/80207573333333333333333472000),(269/1200),(2288080045483/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨17000000000000000000,5,2081,(-3/2)⟩,(17/128),⟨281474976710656,2070,0,0,0,(681380832057951/50000000000000)⟩,0,851274095474,(137349999/5000000),(274700001/10000000),(515629493/100000000)⟩) (.leaf ⟨⟨25200000000000000000,5,2132,(-5/4)⟩,(565/4096),⟨281474976710656,2132,0,0,0,(85535774276429/6250000000000)⟩,0,931442223652,(137799999/5000000),(275600001/10000000),(26498999/5000000)⟩)) (.split (.leaf ⟨⟨22700000000000000000,5,2184,(-3/2)⟩,(543/4096),⟨281474976710656,2180,0,0,0,(1372369086280381/100000000000000)⟩,0,1019160127877,(138249999/5000000),(276500001/10000000),(129588233/25000000)⟩) (.leaf ⟨⟨26200000000000000000,5,2238,(-3/2)⟩,(543/4096),⟨281474976710656,2238,0,0,0,(137544905265839/10000000000000)⟩,0,1115138802901,(138699999/5000000),(277400001/10000000),(519714737/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K0End3D2

namespace ClosedCusp.Dyadic237PriceJ5K4End7D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(269/1200),(541/2400),(2277468557359/1000000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨20200000000000000000,5,2081,(-5/4)⟩,(553/4096),⟨140737488355328,2070,0,0,0,(1362594217603313/100000000000000)⟩,0,989039394069,(138099999/5000000),(276200001/10000000),(514604859/100000000)⟩) (.leaf ⟨⟨23400000000000000000,5,2132,(-5/4)⟩,(553/4096),⟨140737488355328,2132,0,0,0,(171049494801109/12500000000000)⟩,0,1082181470562,(138549999/5000000),(277100001/10000000),(64494447/12500000)⟩)) (.split (.leaf ⟨⟨27000000000000000000,5,2184,(-5/4)⟩,(553/4096),⟨281474976710656,2180,0,0,0,(1372369086280381/100000000000000)⟩,0,1184095135391,(138999999/5000000),(278000001/10000000),(32331647/6250000)⟩) (.leaf ⟨⟨24300000000000000000,5,2238,(-3/2)⟩,(531/4096),⟨281474976710656,2238,0,0,0,(137544905265839/10000000000000)⟩,0,1282714947066,(139399999/5000000),(278800001/10000000),(25325863/5000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K4End7D2

namespace ClosedCusp.Dyadic237PriceJ5K8End11D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(541/2400),(17/75),(90641726929/40000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨18700000000000000000,5,2081,(-5/4)⟩,(135/1024),⟨140737488355328,2070,0,0,0,(1362594217603313/100000000000000)⟩,0,1160648480779,(138899999/5000000),(277800001/10000000),(249990991/50000000)⟩) (.leaf ⟨⟨21600000000000000000,5,2132,(-5/4)⟩,(135/1024),⟨140737488355328,2132,0,0,0,(171049494801109/12500000000000)⟩,0,1257315489345,(139299999/5000000),(278600001/10000000),(15687051/3125000)⟩)) (.split (.leaf ⟨⟨32100000000000000000,5,2184,(-1)⟩,(561/4096),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,1375722274946,(139749999/5000000),(279500001/10000000),(516093039/100000000)⟩) (.leaf ⟨⟨37000000000000000000,5,2238,(-1)⟩,(561/4096),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,1505279934766,(140199999/5000000),(280400001/10000000),(103486483/20000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K8End11D2

namespace ClosedCusp.Dyadic237PriceJ5K12End15D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(17/75),(547/2400),(450940153241/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨22300000000000000000,5,2081,(-1)⟩,(137/1024),⟨140737488355328,2070,0,0,0,(1362594217603313/100000000000000)⟩,0,1348481148740,(139649999/5000000),(279300001/10000000),(249424751/50000000)⟩) (.leaf ⟨⟨25700000000000000000,5,2132,(-1)⟩,(547/4096),⟨140737488355328,2132,0,0,0,(171049494801109/12500000000000)⟩,0,1475473395013,(140099999/5000000),(280200001/10000000),(500180997/100000000)⟩)) (.split (.leaf ⟨⟨29700000000000000000,5,2184,(-1)⟩,(547/4096),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,1614425045114,(140549999/5000000),(281100001/10000000),(20060501/4000000)⟩) (.leaf ⟨⟨34200000000000000000,5,2238,(-1)⟩,(547/4096),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,1748885773103,(140949999/5000000),(281900001/10000000),(503501623/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K12End15D2

namespace ClosedCusp.Dyadic237PriceJ5K16End19D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(547/2400),(11/48),(1121943945067/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨26500000000000000000,5,2081,(-3/4)⟩,(139/1024),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,1566711574280,(140399999/5000000),(280800001/10000000),(248864759/50000000)⟩) (.leaf ⟨⟨23800000000000000000,5,2132,(-1)⟩,(267/2048),⟨140737488355328,2132,0,0,0,(171049494801109/12500000000000)⟩,0,1714255514561,(140849999/5000000),(281700001/10000000),(60813753/12500000)⟩)) (.split (.leaf ⟨⟨27500000000000000000,5,2184,(-1)⟩,(267/2048),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,1875694299732,(141299999/5000000),(282600001/10000000),(48783311/10000000)⟩) (.leaf ⟨⟨31700000000000000000,5,2238,(-1)⟩,(533/4096),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,2052336466859,(141749999/5000000),(283500001/10000000),(489156211/100000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K16End19D2

namespace ClosedCusp.Dyadic237PriceJ5K20End23D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(11/48),(553/2400),(446585354177/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨24500000000000000000,5,2081,(-3/4)⟩,(543/4096),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,1838553064126,(141199999/5000000),(282400001/10000000),(483476813/100000000)⟩) (.leaf ⟨⟨28300000000000000000,5,2132,(-3/4)⟩,(543/4096),⟨140737488355328,2132,0,0,0,(171049494801109/12500000000000)⟩,0,2011697481995,(141649999/5000000),(283300001/10000000),(484788673/100000000)⟩)) (.split (.leaf ⟨⟨25400000000000000000,5,2184,(-1)⟩,(521/4096),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,2201147651393,(142099999/5000000),(284200001/10000000),(473749037/100000000)⟩) (.leaf ⟨⟨37600000000000000000,5,2238,(-3/4)⟩,(271/2048),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,2408439154792,(142549999/5000000),(285100001/10000000),(121853109/25000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K20End23D2

namespace ClosedCusp.Dyadic237PriceJ5K24End27D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(553/2400),(139/600),(444555065999/200000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨22700000000000000000,5,2081,(-3/4)⟩,(531/4096),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,2136093906975,(141949999/5000000),(283900001/10000000),(29381713/6250000)⟩) (.leaf ⟨⟨26200000000000000000,5,2132,(-3/4)⟩,(531/4096),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,2337259020592,(142399999/5000000),(284800001/10000000),(471410441/100000000)⟩)) (.split (.leaf ⟨⟨30200000000000000000,5,2184,(-3/4)⟩,(531/4096),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,2557368714689,(142849999/5000000),(285700001/10000000),(472713473/100000000)⟩) (.leaf ⟨⟨34800000000000000000,5,2238,(-3/4)⟩,(265/2048),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,2798207081565,(143299999/5000000),(286600001/10000000),(59252063/12500000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K24End27D2

namespace ClosedCusp.Dyadic237PriceJ5K28End31D2
open LegendreP2.Skeleton LegendreP2.Proofs G25 G28 H25 K2.PhaseSquareA
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def entry : AbelStep := ⟨(139/600),(559/2400),(1106016251207/500000000000),0,0⟩
private def cert : MovingMix.Tree := (.split (.split (.leaf ⟨⟨21000000000000000000,5,2081,(-3/4)⟩,(517/4096),⟨70368744177664,2070,0,0,0,(272476969425803/20000000000000)⟩,0,2506729421295,(142749999/5000000),(285500001/10000000),(456344593/100000000)⟩) (.leaf ⟨⟨24200000000000000000,5,2132,(-3/4)⟩,(517/4096),⟨70368744177664,2132,0,0,0,(1368175720370449/100000000000000)⟩,0,2742798868988,(143199999/5000000),(286400001/10000000),(457638533/100000000)⟩)) (.split (.leaf ⟨⟨27900000000000000000,5,2184,(-3/4)⟩,(517/4096),⟨140737488355328,2180,0,0,0,(1372186645677567/100000000000000)⟩,0,3001099987822,(143649999/5000000),(287300001/10000000),(458932459/100000000)⟩) (.leaf ⟨⟨32200000000000000000,5,2238,(-3/4)⟩,(129/1024),⟨140737488355328,2238,0,0,0,(343815413457241/25000000000000)⟩,0,3283726429503,(144099999/5000000),(288200001/10000000),(46022637/10000000)⟩)))
private theorem tested : IndependentCutTree.verify (BucketOracle.test DyadicOracle237.bank) cert ActualS8Row237.row 240 entry=true := by decide +kernel
theorem paid (pe : LegendreInputs.PrimeEstimates) : PrimeHeightJob ActualS8Row237.row ActualS8Row237.job5 entry :=
  IndependentCutTree.treeJob (BucketOracle.test DyadicOracle237.bank) (BucketOracle.proves DyadicOracle237.sound pe) pe cert _ _ _ 240 rfl rfl (S8RowBasis.geometry 40).1 (S8RowBasis.geometry 40).2
    (by decide +kernel) (by decide +kernel) tested
#print axioms paid
end ClosedCusp.Dyadic237PriceJ5K28End31D2
